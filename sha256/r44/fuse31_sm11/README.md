# SHA-256 `R=44` SFS `FUSE-31 K=29` — `#1/832` Champion `DK = 0x00080fc1` (`-7.30 b` / `158×` vs `rot=2`)

This directory publishes our **44-round SHA-256 semi-free-start (SFS)** `FUSE-31 K=29 p=7 DZ(12,13)` (`dW[0..6] = dW[12..13] = dW[21..28] = dW[30..43] = 0`, `dW[11] = dW[29] = -DK`, `dW[20] = +DK`, `14` quiet final rounds) census champion **`DK = 0x00080fc1`** (`O1_FUSE r=0 sm=11`, `#1` across all `832` FUSE + Cousin-#2 families), together with dual-target C99/OpenMP + CUDA (`sm_86`) engines, `9` independently verified unmodified 44-round FIPS-180-4 schedule witnesses, and `32` verified 18-round (`r = 26..43`, `dS[30..44] == 0`) upper compression soliton witnesses.

> **Attribution:** Extends the `FUSE-29` (`rot=2`, `DK = 0x1f8003f8`) / OP-1 SFS framework of **Jeremy Benisek (CyberAxe, `@Jbenisek`, `arXiv:2612.35824v1`)** and prior `FUSE-27` (AIMind), Li–Liu–Wang (EUROCRYPT 2024), and Mendel–Nad–Schläffer (EUROCRYPT 2013) SFS work.

---

## Headline Verified A/B Result (RTX 3080 `sm_86`, `6.25 Gevals/s` Stage-B)

| Configuration (`+DK` / `-DK`) | Stage-B GPU Throughput | Verified 44R Schedules | Best `(F_14 + F_11)` | Gain vs `rot=2` |
|---|---:|---:|---:|---:|
| **Baseline `rot=2`** (`0x1f8003f8` / `0xe07ffc08`) | `6,265.91 M/s` | `5 / 5` | `41.3393 b` | baseline |
| **`#1/832` Champion `sm11`** (`0x00080fc1` / `0xfff7f03f`) | `6,251.40 M/s` | **`4 / 4`** | **`34.0345 b`** (`|F_14|=2,304`, `|F_11|=455,008`) | **`-7.3048 b` (`~158×`)** |

### Upper Compression Soliton GPU Sweeps (`2^40` Trials Each on RTX 3080, `r = 26..43`)
- **`DK = 0x00080fc1` (`#1/832`):** `2^40` (`1.10T`) trials in `6.891 s` (**`159.56 Gevals/s`**) -> `134,217,105` exact soliton hits (`2^-13.00001`), `16/16` bundled witnesses verified across all 18 unmodified FIPS-180-4 rounds `r = 26..43` (`dS[30..44] == 0`).
- **`DK = 0x0007f03f` (`Clipped FUSE rot=0`):** `2^40` (`1.10T`) trials in `6.899 s` (**`159.38 Gevals/s`**) -> `134,234,579` exact soliton hits (`2^-12.99982`), `16/16` bundled witnesses verified across `r = 26..43` (`dS[30..44] == 0`).

*(Honest scope note: these witnesses close the full 44-round `FUSE-31` message schedule and the upper 18-round `r = 26..43` compression soliton; bridging the lower `r = 7..25` compression rounds into a full 44-round SFS collision remains open.)*

---

## Quick Verification (`< 3 s`, Zero External Dependencies)

```bash
python3 verify_r44_fuse31_sm11.py
```

Build either dual-target engine for CPU (`gcc`) or CUDA GPU (`nvcc`):

```bash
gcc -O3 -march=native -fopenmp -std=c99 -Wall -Wextra -Werror -x c r44_op1_hybrid_rot0.cu -o r44_op1_hybrid_rot0_cpu -lm
gcc -O3 -std=c99 -Wall -Wextra -Werror -x c r44_soliton_gpu.cu -o r44_soliton_gpu_cpu -lm

nvcc -O3 -arch=sm_86 -Xcompiler "-fopenmp" r44_op1_hybrid_rot0.cu -o r44_op1_hybrid_rot0_gpu
nvcc -O3 -arch=sm_86 r44_soliton_gpu.cu -o r44_soliton_gpu
```
