#!/usr/bin/env python3
"""
Proposal P4 (T-1e87dbaa) on snowhite:
SLIDE40 1-Word CV Defect (dH_in = 2^31 * e_0) vs TSB 2-Word CV Defect (2^31 * (e_0 + e_4))
Block-2 Feed-Forward / Front-Absorption / Stern-Vent Gate-1 Suite (n = 4..8 rounds).

Uses UNMODIFIED STOCK CaDiCaL 3.1.0 with --lrat:
  - Every UNSAT result is machine-certified by standalone ANSI C lrat_check.
  - Every SAT result is verified bit-for-bit by independent pure-Python FIPS-180-4 SHA-256.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

M32 = 0xFFFFFFFF
K40 = [
    0x428A2F98, 0x71374491, 0xB5C0FBCF, 0xE9B5DBA5, 0x3956C25B, 0x59F111F1, 0x923F82A4, 0xAB1C5ED5,
    0xD807AA98, 0x12835B01, 0x243185BE, 0x550C7DC3, 0x72BE5D74, 0x80DEB1FE, 0x9BDC06A7, 0xC19BF174,
    0xE49B69C1, 0xEFBE4786, 0x0FC19DC6, 0x240CA1CC, 0x2DE92C6F, 0x4A7484AA, 0x5CB0A9DC, 0x76F988DA,
    0x983E5152, 0xA831C66D, 0xB00327C8, 0xBF597FC7, 0xC6E00BF3, 0xD5A79147, 0x06CA6351, 0x14292967,
    0x27B70A85, 0x2E1B2138, 0x4D2C6DFC, 0x53380D13, 0x650A7354, 0x766A0ABB, 0x81C2C92E, 0x92722C85,
]

CADICAL_CANDIDATES = [
    os.environ.get("CADICAL_BIN", ""),
    shutil.which("cadical") or "",
    "/usr/local/bin/cadical",
    "/usr/bin/cadical",
]

SCRIPT_DIR = Path(__file__).resolve().parent
OUT_DIR = Path("out")
ARM_FILTER = ""
WORK_DIR: Path | None = None


def ror32(x, n):
    return ((x >> n) | ((x << (32 - n)) & M32)) & M32


def S0(x):
    return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22)


def S1(x):
    return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25)


def ch(e, f, g):
    return (e & f) ^ ((~e & M32) & g)


def maj(a, b, c):
    return (a & b) ^ (a & c) ^ (b & c)


def sha256_n_rounds(cv, w_list, k_start=0):
    a, b, c, d, e, f, g, h = [x & M32 for x in cv]
    for t, wt in enumerate(w_list):
        t1 = (h + S1(e) + ch(e, f, g) + K40[k_start + t] + wt) & M32
        t2 = (S0(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    st = [a, b, c, d, e, f, g, h]
    ff = [(cv[i] + st[i]) & M32 for i in range(8)]
    return st, ff


class TseitinCNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.named = {}

    def var(self):
        self.nvars += 1
        return self.nvars

    def word(self, name=None):
        w = [self.var() for _ in range(32)]
        if name:
            self.named[name] = w
        return w

    def const_bit(self, val):
        if not hasattr(self, "_true_v"):
            self._true_v = self.var()
            self.clauses.append([self._true_v])
        return self._true_v if val else -self._true_v

    def eq(self, a, b):
        if a == b:
            return
        self.clauses.append([-a, b])
        self.clauses.append([a, -b])

    def eq_word(self, a, b):
        for x, y in zip(a, b):
            self.eq(x, y)

    def xor2(self, a, b):
        z = self.var()
        self.clauses.extend([
            [-a, -b, -z], [a, b, -z], [a, -b, z], [-a, b, z]
        ])
        return z

    def xor3(self, a, b, c):
        z = self.var()
        self.clauses.extend([
            [a, b, c, -z], [a, -b, -c, -z], [-a, b, -c, -z], [-a, -b, c, -z],
            [-a, -b, -c, z], [-a, b, c, z], [a, -b, c, z], [a, b, -c, z],
        ])
        return z

    def and2(self, a, b):
        z = self.var()
        self.clauses.extend([[-a, -b, z], [a, -z], [b, -z]])
        return z

    def maj3(self, a, b, c):
        z = self.var()
        self.clauses.extend([
            [-a, -b, z], [-a, -c, z], [-b, -c, z],
            [a, b, -z], [a, c, -z], [b, c, -z],
        ])
        return z

    def ch3(self, e, f, g):
        z = self.var()
        self.clauses.extend([
            [-e, -f, z], [-e, f, -z],
            [e, -g, z], [e, g, -z],
            [-f, -g, z], [f, g, -z],
        ])
        return z

    def rotr(self, w, n):
        return [w[(i + n) % 32] for i in range(32)]

    def S0(self, w):
        r2, r13, r22 = self.rotr(w, 2), self.rotr(w, 13), self.rotr(w, 22)
        return [self.xor3(r2[i], r13[i], r22[i]) for i in range(32)]

    def S1(self, w):
        r6, r11, r25 = self.rotr(w, 6), self.rotr(w, 11), self.rotr(w, 25)
        return [self.xor3(r6[i], r11[i], r25[i]) for i in range(32)]

    def add2(self, a, b):
        s = []
        carry = None
        for i in range(32):
            if i == 0:
                s.append(self.xor2(a[0], b[0]))
                carry = self.and2(a[0], b[0])
            elif i == 31:
                s.append(self.xor3(a[31], b[31], carry))
            else:
                s.append(self.xor3(a[i], b[i], carry))
                carry = self.maj3(a[i], b[i], carry)
        return s

    def add_const(self, a, kval):
        kval &= M32
        if kval == 0:
            return list(a)
        s = []
        carry = None
        for i in range(32):
            kb = (kval >> i) & 1
            if carry is None:
                if kb == 0:
                    s.append(a[i])
                else:
                    s.append(-a[i])
                    carry = a[i]
            else:
                if kb == 0:
                    s.append(self.xor2(a[i], carry))
                    if i < 31:
                        carry = self.and2(a[i], carry)
                else:
                    s.append(-self.xor2(a[i], carry))
                    if i < 31:
                        # carry_out = a[i] OR carry
                        c = self.var()
                        self.clauses.extend([[a[i], carry, -c], [-a[i], c], [-carry, c]])
                        carry = c
        return s

    def flip_msb(self, w):
        out = list(w)
        out[31] = -out[31]
        return out

    def write(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def build_gate1_cnf(mode, defect, n, k_start=0, equal_w=False):
    """
    mode:
      - 'FF':     S'_0 - S_0 = dH_in  AND  S'_n - S_n = -dH_in (full n-round feed-forward collision)
      - 'absorb': S'_0 - S_0 = dH_in  AND  S'_n == S_n         (front absorption to clean state)
      - 'vent':   S'_0 == S_0         AND  S'_n - S_n = -dH_in (stern/rear feed-forward vent)
    defect:
      - '1w_e0':   dH_in = (2^31, 0, 0, 0, 0, 0, 0, 0)  [SLIDE40 1-word]
      - '1w_e4':   dH_in = (0, 0, 0, 0, 2^31, 0, 0, 0)  [1-word E]
      - '2w_e0e4': dH_in = (2^31, 0, 0, 0, 2^31, 0, 0, 0) [TSB 2-word control]
    """
    cnf = TseitinCNF()
    # Initial 8-word state CV = [a, b, c, d, e, f, g, h]
    cvL = [cnf.word(f"CVL_{i}") for i in range(8)]
    if mode == "vent":
        cvR = list(cvL)
    else:
        cvR = list(cvL)
        if defect in ("1w_e0", "2w_e0e4"):
            cvR[0] = cnf.flip_msb(cvL[0])
        if defect in ("1w_e4", "2w_e0e4"):
            cvR[4] = cnf.flip_msb(cvL[4])
    for i in range(8):
        cnf.named[f"CVR_{i}"] = cvR[i]

    def run_copy(cv, tag, w_words):
        a, b, c, d, e, f, g, h = cv
        for t in range(n):
            wt = w_words[t]
            s1e = cnf.S1(e)
            che = [cnf.ch3(e[i], f[i], g[i]) for i in range(32)]
            t1 = cnf.add2(cnf.add2(cnf.add2(cnf.add_const(h, K40[k_start + t]), s1e), che), wt)
            s0a = cnf.S0(a)
            maja = [cnf.maj3(a[i], b[i], c[i]) for i in range(32)]
            t2 = cnf.add2(s0a, maja)
            new_e = cnf.add2(d, t1)
            new_a = cnf.add2(t1, t2)
            h, g, f, e, d, c, b, a = g, f, e, new_e, c, b, a, new_a
        return [a, b, c, d, e, f, g, h]

    wL = [cnf.word(f"WL_{t}") for t in range(n)]
    if equal_w:
        wR = list(wL)
    else:
        wR = [cnf.word(f"WR_{t}") for t in range(n)]
    for t in range(n):
        cnf.named[f"WR_{t}"] = wR[t]

    stL = run_copy(cvL, "L", wL)
    stR = run_copy(cvR, "R", wR)

    # Terminal condition on S_n (note -2^31 == +2^31 mod 2^32 == flip MSB!)
    if mode == "absorb":
        for i in range(8):
            cnf.eq_word(stL[i], stR[i])
    else:
        # Both 'FF' and 'vent' require stR[i] - stL[i] == -dH_in[i] == dH_in[i] (since dH_in is 0 or 2^31!)
        for i in range(8):
            need_flip = (i == 0 and defect in ("1w_e0", "2w_e0e4")) or (i == 4 and defect in ("1w_e4", "2w_e0e4"))
            if need_flip:
                cnf.eq_word(stR[i], cnf.flip_msb(stL[i]))
            else:
                cnf.eq_word(stR[i], stL[i])
    return cnf


ARMS = [
    # Family A: SLIDE40 1-word e_0 FULL n-round Feed-Forward Collision (H'_out == H_out)
    ("01_A1_1w_e0_FF_n4", dict(mode="FF", defect="1w_e0", n=4, k_start=0)),
    ("02_A2_1w_e0_FF_n5", dict(mode="FF", defect="1w_e0", n=5, k_start=0)),
    ("03_A3_1w_e0_FF_n6", dict(mode="FF", defect="1w_e0", n=6, k_start=0)),
    ("04_A4_1w_e0_FF_n7", dict(mode="FF", defect="1w_e0", n=7, k_start=0)),

    # Family B: SLIDE40 1-word e_0 FRONT ABSORPTION (dS_0 = 2^31 e_0 -> dS_n = 0)
    ("05_B1_1w_e0_absorb_n4", dict(mode="absorb", defect="1w_e0", n=4, k_start=0)),
    ("06_B2_1w_e0_absorb_n5", dict(mode="absorb", defect="1w_e0", n=5, k_start=0)),
    ("07_B3_1w_e0_absorb_n6", dict(mode="absorb", defect="1w_e0", n=6, k_start=0)),

    # Family C: SLIDE40 1-word e_0 STERN/REAR VENT (dS_0 = 0 -> dS_n = 2^31 e_0, K40[40-n..39])
    ("08_C1_1w_e0_vent_n4", dict(mode="vent", defect="1w_e0", n=4, k_start=36)),
    ("09_C2_1w_e0_vent_n5", dict(mode="vent", defect="1w_e0", n=5, k_start=35)),
    ("10_C3_1w_e0_vent_n6", dict(mode="vent", defect="1w_e0", n=6, k_start=34)),
    ("11_C4_1w_e0_vent_n7", dict(mode="vent", defect="1w_e0", n=7, k_start=33)),
    ("12_C5_1w_e0_vent_n8", dict(mode="vent", defect="1w_e0", n=8, k_start=32)),

    # Family D: TSB 2-word (e_0 + e_4) Controls (reconciling Paper v2.5 Gate-1!)
    ("13_D1_2w_e0e4_FF_n4", dict(mode="FF", defect="2w_e0e4", n=4, k_start=0)),
    ("14_D2_2w_e0e4_FF_n5", dict(mode="FF", defect="2w_e0e4", n=5, k_start=0)),
    ("15_D3_2w_e0e4_FF_n6", dict(mode="FF", defect="2w_e0e4", n=6, k_start=0)),
    ("16_D4_2w_e0e4_absorb_n5", dict(mode="absorb", defect="2w_e0e4", n=5, k_start=0)),

    # Bonus exact-threshold closures (n = 7, 8 across Families A, B, D)
    ("17_A5_1w_e0_FF_n8", dict(mode="FF", defect="1w_e0", n=8, k_start=0)),
    ("18_B4_1w_e0_absorb_n7", dict(mode="absorb", defect="1w_e0", n=7, k_start=0)),
    ("19_B5_1w_e0_absorb_n8", dict(mode="absorb", defect="1w_e0", n=8, k_start=0)),
    ("20_D5_2w_e0e4_FF_n7", dict(mode="FF", defect="2w_e0e4", n=7, k_start=0)),
    ("21_D6_2w_e0e4_FF_n8", dict(mode="FF", defect="2w_e0e4", n=8, k_start=0)),
    ("22_D7_2w_e0e4_absorb_n7", dict(mode="absorb", defect="2w_e0e4", n=7, k_start=0)),
]


def find_cadical():
    for p in CADICAL_CANDIDATES:
        if p and os.path.isfile(p) and os.access(p, os.X_OK):
            return p
    raise FileNotFoundError("stock cadical binary not found (set CADICAL_BIN or install cadical in PATH)")


def ensure_lrat_check(work_dir: Path):
    bin_path = work_dir / "lrat_check"
    if not bin_path.exists():
        src = SCRIPT_DIR / "lrat_check.c"
        tmp_bin = work_dir / f"lrat_check_{os.getpid()}"
        subprocess.run(["gcc", "-O3", "-Wall", "-Wextra", str(src), "-o", str(tmp_bin)], check=True, timeout=60)
        os.replace(tmp_bin, bin_path)
    return str(bin_path)


def decode_word(vals, bit_vars):
    w = 0
    for i, lit in enumerate(bit_vars):
        v = abs(lit)
        b = vals.get(v, False)
        if lit < 0:
            b = not b
        if b:
            w |= (1 << i)
    return w


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_one(arm, work_dir: Path, out_dir: Path, timeout_s: int = 180):
    name, spec = arm
    cadical = find_cadical()
    lrat_check = ensure_lrat_check(work_dir)
    t0 = time.time()
    cnf = build_gate1_cnf(**spec)
    cnf_path = work_dir / f"{name}.cnf"
    lrat_path = work_dir / f"{name}.lrat"
    cnf.write(cnf_path)

    cmd = [cadical, "--lrat", "--no-binary", "-t", str(min(120, timeout_s)), str(cnf_path), str(lrat_path)]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s + 30)
    dt = time.time() - t0
    out = res.stdout + "\n" + res.stderr

    verdict = "UNKNOWN"
    if "s SATISFIABLE" in out:
        verdict = "SAT"
    elif "s UNSATISFIABLE" in out:
        verdict = "UNSAT"

    confl = -1
    for line in out.splitlines():
        if line.startswith("c conflicts:"):
            parts = line.split()
            if len(parts) >= 3:
                try:
                    confl = int(parts[2])
                except ValueError:
                    pass

    rec = {
        "arm": name,
        "spec": spec,
        "vars": cnf.nvars,
        "clauses": len(cnf.clauses),
        "verdict": verdict,
        "rc": res.returncode,
        "wall_s": round(dt, 3),
        "conflicts": confl,
        "cnf_sha256": sha256_file(cnf_path),
    }

    if verdict == "UNSAT":
        chk = subprocess.run([lrat_check, str(cnf_path), str(lrat_path)], capture_output=True, text=True, timeout=180)
        rec["lrat_ok"] = (chk.returncode == 0)
        rec["lrat_msg"] = (chk.stdout + " " + chk.stderr).strip()[:200]
        rec["lrat_bytes"] = lrat_path.stat().st_size if lrat_path.exists() else 0
        rec["lrat_sha256"] = sha256_file(lrat_path) if lrat_path.exists() else ""
        # Copy compact LRAT proofs (< 2 MB) back to out_dir as permanent receipts
        if rec["lrat_ok"] and rec["lrat_bytes"] <= 2_000_000:
            (out_dir / f"{name}.cnf").write_bytes(cnf_path.read_bytes())
            (out_dir / f"{name}.lrat").write_bytes(lrat_path.read_bytes())
    elif verdict == "SAT":
        vals = {}
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    lit = int(tok)
                    if lit == 0:
                        continue
                    vals[abs(lit)] = (lit > 0)
        cvL = [decode_word(vals, cnf.named[f"CVL_{i}"]) for i in range(8)]
        cvR = [decode_word(vals, cnf.named[f"CVR_{i}"]) for i in range(8)]
        wL = [decode_word(vals, cnf.named[f"WL_{t}"]) for t in range(spec["n"])]
        wR = [decode_word(vals, cnf.named[f"WR_{t}"]) for t in range(spec["n"])]
        stL, ffL = sha256_n_rounds(cvL, wL, k_start=spec["k_start"])
        stR, ffR = sha256_n_rounds(cvR, wR, k_start=spec["k_start"])
        # Verify exact target
        d_expected = [0] * 8
        if spec["defect"] in ("1w_e0", "2w_e0e4"):
            d_expected[0] = 0x80000000
        if spec["defect"] in ("1w_e4", "2w_e0e4"):
            d_expected[4] = 0x80000000
        cv_diff = [(cvR[i] - cvL[i]) & M32 for i in range(8)]
        st_diff = [(stR[i] - stL[i]) & M32 for i in range(8)]
        if spec["mode"] == "FF":
            fips_ok = (cv_diff == d_expected) and (ffL == ffR) and (wL != wR)
        elif spec["mode"] == "absorb":
            fips_ok = (cv_diff == d_expected) and (stL == stR)
        elif spec["mode"] == "vent":
            fips_ok = (cvL == cvR) and (st_diff == d_expected)
        else:
            fips_ok = False
        rec["fips_ok"] = fips_ok
        rec["active_w_count"] = sum(1 for a, b in zip(wL, wR) if a != b)
        rec["active_w_hw"] = sum((a ^ b).bit_count() for a, b in zip(wL, wR))
        witness = {
            "arm": name,
            "spec": spec,
            "fips_ok": fips_ok,
            "cvL": [f"{x:08x}" for x in cvL],
            "cvR": [f"{x:08x}" for x in cvR],
            "wL": [f"{x:08x}" for x in wL],
            "wR": [f"{x:08x}" for x in wR],
            "dW_xor": [f"{a ^ b:08x}" for a, b in zip(wL, wR)],
            "dW_mod": [f"{(a - b) & M32:08x}" for a, b in zip(wL, wR)],
            "stL": [f"{x:08x}" for x in stL],
            "stR": [f"{x:08x}" for x in stR],
            "ffL": [f"{x:08x}" for x in ffL],
            "ffR": [f"{x:08x}" for x in ffR],
        }
        (out_dir / f"WITNESS_{name}.json").write_text(json.dumps(witness, indent=2) + "\n")

    (out_dir / f"RESULT_{name}.json").write_text(json.dumps(rec, indent=2) + "\n")
    return rec


def main():
    args = [a for a in sys.argv[1:] if a != "--verify-all-lrat"]
    verify_all = "--verify-all-lrat" in sys.argv[1:]
    out_dir = Path(args[0]) if len(args) >= 1 else None
    arm_filter = args[1] if len(args) >= 2 else ""

    selected = [a for a in ARMS if a[0].startswith(arm_filter)] if arm_filter else ARMS
    if not selected:
        print(f"ERROR: no arm matches {arm_filter!r}", file=sys.stderr)
        sys.exit(2)

    with tempfile.TemporaryDirectory(prefix="p4_slide40_") as td:
        work_dir = Path(td)
        target_out = out_dir if out_dir is not None else (work_dir / "out")
        target_out.mkdir(parents=True, exist_ok=True)
        n_unsat = n_sat = 0
        for arm in selected:
            rec = run_one(arm, work_dir=work_dir, out_dir=target_out)
            if rec["verdict"] == "UNSAT":
                assert rec.get("lrat_ok"), f"LRAT verification failed on {rec['arm']}"
                n_unsat += 1
            elif rec["verdict"] == "SAT":
                assert rec.get("fips_ok"), f"FIPS replay failed on {rec['arm']}"
                n_sat += 1
            else:
                raise RuntimeError(f"Unexpected verdict {rec['verdict']} on {rec['arm']}")
            extra = f"lrat={rec.get('lrat_ok')}" if rec["verdict"] == "UNSAT" else f"fips={rec.get('fips_ok')} w_hw={rec.get('active_w_hw', '-')}"
            print(
                f"  {rec['arm']:26s} | {rec['verdict']:7s} | {rec['wall_s']:7.3f}s | confl={rec['conflicts']:9d} | vars={rec['vars']} cl={rec['clauses']} | {extra}",
                flush=True,
            )
        if verify_all:
            print(f"[PASS] Verified all {n_unsat} UNSAT (LRAT) + {n_sat} SAT (FIPS-180-4) Slide40 arms cleanly!")
    print("CRAM_VERDICT_MODE=strict")
    print("CRAM_VERDICT=DONE")


if __name__ == "__main__":
    main()
