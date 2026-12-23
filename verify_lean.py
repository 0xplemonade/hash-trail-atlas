"""Audit the atlas's standalone, single-namespace Lean modules.

Source inventory is a consistency check for the conventions of this corpus.
Only the Lean run checks proofs and their reported axiom dependencies.
"""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
PROOF_DIRS = {
    "sha256/r39_b31_k31_naf5/proofs": 90,
    "sha256/r40/proofs": 15,
    "blake3/proofs": 13,
    "sha3/proofs": 10,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BLOCK = re.compile(r"/-|-/")


def strip_comments(text):
    """Mask comments, including nested /- -/ comments, preserving line numbers."""
    parts, pos = [], 0
    start = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
    while match := start.search(text, pos):
        parts.append(text[pos:match.start()])
        pos = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                mark = BLOCK.search(text, pos)
                if not mark:
                    raise ValueError("unclosed Lean block comment")
                depth += 1 if mark[0] == "/-" else -1
                pos = mark.end()
        parts.append(" " + "\n" * text.count("\n", match.start(), pos))
    parts.append(text[pos:])
    return "".join(parts)


DECL = re.compile(r"^(?:(?:public|protected)\s+)?(?:theorem|lemma)\s+([\w'.]+)(?=\s|:|$)")
PRINT = re.compile(r"#print\s+axioms\s+([\w.']+)")
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|bv_decide|native_decide|axiom)\b")
THEOREM = re.compile(r"\b(?:theorem|lemma)\b")


def inventory(text):
    ns = None
    opened = False
    sections = []
    declared, prints = Counter(), {}
    for number, line in enumerate(strip_comments(text).splitlines(), 1):
        line = line.strip()
        if bad := FORBIDDEN.search(line):
            raise ValueError(f"line {number}: disallowed token {bad[0]}")
        if line.startswith("namespace "):
            if opened:
                raise ValueError(f"line {number}: expected one namespace")
            ns, opened = line.split()[1], True
        elif line == "section" or line.startswith("section "):
            toks = line.split()
            sections.append(toks[1] if len(toks) > 1 else None)
        elif line == "end" or line.startswith("end "):
            toks = line.split()
            target = toks[1] if len(toks) > 1 else None
            if sections and sections[-1] == target:
                sections.pop()
            elif target is not None and target == ns and not sections:
                ns = None
            else:
                raise ValueError(f"line {number}: namespace/section mismatch")
        elif line.startswith("#print"):
            cmd = PRINT.fullmatch(line)
            if not cmd:
                raise ValueError(f"line {number}: unexpected print command")
            name = cmd[1]
            prints[number] = f"{ns}.{name}" if ns and not name.startswith(f"{ns}.") else name
        elif match := DECL.match(line):
            if not ns:
                raise ValueError(f"line {number}: expected namespaced theorem")
            declared[f"{ns}.{match[1]}"] += 1
        elif THEOREM.search(line) and not line.startswith(("private theorem ", "private lemma ")):
            raise ValueError(f"line {number}: unsupported declaration form")
    if ns or sections or not declared or any(v != 1 for v in declared.values()):
        raise ValueError("expected a closed namespace with unique public theorems")
    requests = Counter(prints.values())
    if requests != declared:
        raise ValueError(f"missing checks {declared - requests}, unexpected checks {requests - declared}")
    return prints


REPORT = re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")


def check_messages(lines, expected):
    remaining = expected.copy()
    for raw in lines:
        msg = json.loads(raw)
        body = msg["data"].strip()
        if msg["severity"] == "error" or (msg["severity"] == "warning" and "sorry" in body):
            raise ValueError(body)
        result = REPORT.fullmatch(body)
        if not result:
            continue
        row = msg["pos"]["line"]
        if msg["severity"] != "information" or remaining.pop(row, None) != result[1]:
            raise ValueError(f"unexpected axiom report at line {row}: {body}")
        if result[2] is not None:
            deps = {a.strip() for a in result[2].split(",")}
            if deps - ALLOWED:
                raise ValueError(f"{result[1]} depends on disallowed axioms {deps - ALLOWED}")
    if remaining:
        raise ValueError(f"Lean did not report all requested names: {remaining}")


DIAG_BAD = re.compile(r"(?:^|:\s*)(?:error|warning):|\bsorry\b", re.IGNORECASE)


def check_plain_messages(lines, expected, stderr=""):
    """Verify plain-text stdout/stderr (e.g. zksecurity/leap shim) in strict source order."""
    if stderr and stderr.strip():
        raise ValueError(f"unexpected stderr: {stderr.strip()}")
    ordered = [expected[row] for row in sorted(expected)]
    merged = []
    pending = None
    for raw in lines:
        body = raw.strip()
        if not body:
            continue
        if DIAG_BAD.search(body):
            raise ValueError(body)
        if pending is not None:
            pending = f"{pending} {body}"
            if "]" in body:
                merged.append(pending)
                pending = None
        elif "depends on axioms: [" in body and "]" not in body:
            pending = body
        else:
            merged.append(body)
    if pending is not None:
        raise ValueError(f"unterminated axiom list: {pending}")
    idx = 0
    for body in merged:
        result = REPORT.fullmatch(body)
        if not result:
            raise ValueError(f"unexpected output line: {body}")
        if idx >= len(ordered) or result[1] != ordered[idx]:
            want = ordered[idx] if idx < len(ordered) else "<end>"
            raise ValueError(f"unexpected axiom report (expected {want}): {body}")
        if result[2] is not None:
            deps = {a.strip() for a in result[2].split(",")}
            if deps - ALLOWED:
                raise ValueError(f"{result[1]} depends on disallowed axioms {deps - ALLOWED}")
        idx += 1
    if idx != len(ordered):
        raise ValueError(f"Lean did not report all requested names: {ordered[idx:]}")


def verify_corpus(root, lean, plain=False, only=None):
    root = Path(root).resolve()
    files = []
    for folder, count in PROOF_DIRS.items():
        group = sorted((root / folder).glob("*.lean"))
        if len(group) != count:
            raise ValueError(f"{folder}: expected {count} modules, found {len(group)}")
        files.extend(group)
    file_set = {path.resolve() for path in files}
    only_set = None
    if only is not None:
        only_set = set()
        for entry in only:
            candidate = Path(entry)
            resolved = (candidate if candidate.is_absolute() else root / candidate).resolve()
            if resolved not in file_set:
                raise ValueError(f"--only path is not a corpus module: {entry}")
            only_set.add(resolved)
    total = 0
    checked = 0
    mem_mb = os.environ.get("LEAN_MEM_MB", "5120")
    to_check = [p for p in files if only_set is None or p.resolve() in only_set] if lean else []
    check_total = len(to_check)
    for path in files:
        try:
            expected = inventory(path.read_text(encoding="utf-8"))
            if lean and (only_set is None or path.resolve() in only_set):
                checked += 1
                t0 = time.monotonic()
                rel = path.relative_to(root)
                print(f"[{checked}/{check_total}] {rel} ({len(expected)} thms) ... ", end="", flush=True)
                cmd = [lean, str(path)] if plain else [lean, "-M", mem_mb, "-j1", "--json", str(path)]
                run = subprocess.run(
                    cmd,
                    capture_output=True, text=True, cwd=root,
                )
                dt = time.monotonic() - t0
                if run.returncode:
                    print(f"FAIL ({dt:.1f}s, exit {run.returncode})", flush=True)
                    raise ValueError(f"Lean exited {run.returncode}\n{run.stdout}{run.stderr}")
                if plain:
                    check_plain_messages(run.stdout.splitlines(), expected, run.stderr)
                else:
                    check_messages(run.stdout.splitlines(), expected)
                print(f"OK ({dt:.1f}s)", flush=True)
        except (ValueError, KeyError) as err:
            raise ValueError(f"{path.name}: {err}") from err
        total += len(expected)
    mode = "Lean plain checked" if plain else "Lean checked"
    if not lean:
        status = "source inventory only, no proofs checked"
    elif only_set is None:
        status = mode
    else:
        status = f"full inventory checked; {checked}/{len(files)} modules {mode}"
    print(f"{len(files)} modules, {total} public theorems ({status})")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory-only", action="store_true", help="skip Lean and compare source names only")
    parser.add_argument("--plain", action="store_true", help="invoke lean without -j1/--json and verify plain-text axiom reports (e.g. zksecurity/leap)")
    parser.add_argument("--only", nargs="+", metavar="PATH", help="run Lean only on these corpus .lean files while still checking full corpus inventory and counts")
    args = parser.parse_args()
    verify_corpus(ROOT, None if args.inventory_only else os.environ.get("LEAN_BIN") or "lean", plain=args.plain, only=args.only)
