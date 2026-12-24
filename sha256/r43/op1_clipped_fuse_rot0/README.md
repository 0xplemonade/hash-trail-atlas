# SHA-256 `R=43` SFS OP-1 — Clipped FUSE `rot=0` (`DK = 0x0007f03f`, `-7.33 b` / `160.6×` Stage-2 Fiber Speedup)

This directory publishes the **Clipped FUSE `rot=0`** (`+DK = 0x0007f03f`, `-DK = 0xfff80fc1`, `M_slice = 0x00083043`, `fix_v = 0x00002002`) upgrade for **Open Problem 1** of 43-round SHA-256 semi-free-start (SFS) cryptanalysis (`p = 6`, coupled zero-word deletion `dW[11] = dW[12] = 0`, single kick `dW[28] = -DK`, `14` quiet final rounds `W[29..42] = 0`), together with dual-target C99/OpenMP + CUDA (`sm_86`) engines and `30` independently verified unmodified 43-round FIPS-180-4 schedule witnesses plus `16` verified 18-round (`r = 25..42`) compression soliton witnesses and `20` `HW(d14) <= 2` bridge hubs.

> **Attribution:** Directly extends the 42-round `FUSE-29` (`rot=2`, `DK = 0x1f8003f8`) and 43-round OP-1 framework of **Jeremy Benisek (CyberAxe, `@Jbenisek`, `arXiv:2612.35824v1`)** and prior `FUSE-27` (AIMind), Li–Liu–Wang (EUROCRYPT 2024), and Mendel–Nad–Schläffer (EUROCRYPT 2013) SFS work.

---

## Headline Verified A/B Result (RTX 3080 `sm_86`, `6.25 Gevals/s` Stage-B)

Swapping `DK` from `rot=2` (`0x1f8003f8`, inherited from the 42-round witness) to **right-shift-clipped `rot=0` (`0x0007f03f`)** doubles the `B(-DK)` slice bank (`1,769 → 3,482` slices) and cuts the Stage-2 `(F_13 + F_10)` fiber sum by **`-7.33 bits` (`160.6×` Stage-2 speedup)** in matched-hardware GPU runs:

| Configuration | `+DK` / `-DK` | Stage-B GPU Throughput | Verified 43R Schedules | Best `(F_13 + F_10)` | Best `SUM4` (`F_13+F_10+F_28+F_14`) |
|---|---|---:|---:|---:|---:|
| **Baseline `rot=2`** | `0x1f8003f8` / `0xe07ffc08` | `6,277.65 M/s` | `5 / 5` | `41.5321 b` | — |
| **Clipped FUSE `rot=0`** (`3` seeds) | `0x0007f03f` / `0xfff80fc1` | `6,253.87 M/s` | **`25 / 25`** | **`34.2047 b`** (**`-7.33 b` / `160.6×`**) | **`79.48 b`** (`rot0_seed44 #8`) |

### Upper Soliton & Bridge Hub Sweeps (`2^40` Trials Each on RTX 3080)
- **Soliton kernel (`r = 25..28 -> dS[29] = 0` on `M_slice = 0x00083043`):** `1,099,511,627,776` (`2^40`) trials at **`157.105 Gevals/s`** -> `134,212,318` exact soliton hits (`2^-13.0001`). All `16` bundled witnesses replay cleanly across **18 unmodified FIPS-180-4 compression rounds (`r = 25..42`)** paired with `rot0_seed43 #1` (`dS[29] == 0` and `dS[43] == 0`).
- **Bridge hub kernel (`HW(d14) <= 2`):** `2^40` trials at **`311.909 Gevals/s`** -> `5,202` hits saturating **`20` unique `w19` hubs** (`16` with `d14 = 0x00002004`, `4` with `d14 = 0x00000101`).

*(Honest scope note: these witnesses close the full 43-round OP-1 message schedule and the upper 18-round `r = 25..42` compression soliton; closing the lower `r = 6..24` compression bridge into a full 43-round SFS collision remains open.)*

---

## Quick Verification (`< 3 s`, Zero External Dependencies)

```bash
python3 verify_r43_op1_rot0.py
```

Build either dual-target engine for CPU (`gcc`) or CUDA GPU (`nvcc`):

```bash
# CPU (ISO C99 + OpenMP)
gcc -O3 -march=native -fopenmp -std=c99 -Wall -Wextra -Werror -x c r43_op1_hybrid_rot0.cu -o r43_op1_hybrid_rot0_cpu -lm
gcc -O3 -std=c99 -Wall -Wextra -Werror -x c r43_op1_rot0_soliton.cu -o r43_op1_rot0_soliton_cpu -lm

# CUDA GPU (e.g. RTX 3080 sm_86)
nvcc -O3 -arch=sm_86 -Xcompiler "-fopenmp" r43_op1_hybrid_rot0.cu -o r43_op1_hybrid_rot0_gpu
nvcc -O3 -arch=sm_86 r43_op1_rot0_soliton.cu -o r43_op1_rot0_soliton_gpu
```

---

## File Map

| File | Description |
|---|---|
| [`r43_op1_rot0_witnesses.json`](r43_op1_rot0_witnesses.json) | Complete machine-readable corpus: A/B GPU benchmark metadata, all `30` verified 43R FIPS-180-4 schedules (`25` `rot=0` + `5` `rot=2`), `16` verified 18-round (`r = 25..42`) compression soliton witnesses, and `20` unique `HW(d14) <= 2` bridge hubs. |
| [`r43_op1_hybrid_rot0.cu`](r43_op1_hybrid_rot0.cu) | Cross-platform (Linux `gcc`/`nvcc` + Windows MSVC `nvcc`) dual-target 43R OP-1 schedule miner defaulting to Clipped FUSE `rot=0` (`--dk 0x0007f03f`, `--seed`, `--bitset-m`, `--pairs-m`). |
| [`r43_op1_rot0_soliton.cu`](r43_op1_rot0_soliton.cu) | Cross-platform dual-target CUDA/C99 `r = 25..28` soliton & `HW(d14) <= 2` bridge hub engine (`--selftest`, `--bridge`). |
| [`verify_r43_op1_rot0.py`](verify_r43_op1_rot0.py) | Standalone zero-dependency unmodified FIPS-180-4 verifier + C99 build & `--selftest` harness (also invoked by top-level `verify_atlas.py`). |
