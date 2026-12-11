# Certified Two-Sided Critical Percolation Thresholds in Three and Higher Dimensions

[![CI](https://github.com/lluiseriksson/percolation-geodesic-fiber-bounds/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/percolation-geodesic-fiber-bounds/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Companion verification repository (Lean 4.36.0 pure `Init`, zero-float exact rational Python verifier, and exact `__int128` C++17 certifier) for:

> **Lluis Eriksson**, *Certified Two-Sided Critical Percolation Thresholds in Three and Higher Dimensions via Canonical Geodesic Chord-Overlap Automata and Fiber-Enriched Quotient Growth Processes*, AIRR.SCIENCE (`ARR-2026-3KFCQQW5KS9T48TP`, December 2026).  
> Canonical paper: https://airr.science/papers/ARR-2026-3KFCQQW5KS9T48TP/

## Main Certified Threshold Brackets (100% Exact $\mathbb{Z}/\mathbb{Q}$, Zero Floating-Point Trust)

| Lattice & Model | Certified Lower Bound | Certified Upper Bound | Standing Deterministic Benchmarks |
| :--- | :--- | :--- | :--- |
| $\mathbb{Z}^3$ Bond | **`4401/20000 = 0.22005`** (`M=11`, 2,643,440 states) | `0.347297` (Yu–Wierman 2021) | SAW $1/\mu(\mathbb{Z}^3) \approx 0.21349$ (Qiu Nov 2026: `0.21133`) |
| $\mathbb{Z}^3$ Bond (Lean 4 kernel) | **`4271/20000 = 0.21355`** (`M=4`, 22 $O_h$-states) | `0.347297` | Breaks exact Hammersley barrier $1/\mu(\mathbb{Z}^3)$ inside Lean 4 kernel |
| $\mathbb{Z}^3$ Site | **`317/1250 = 0.25360`** (`M=11`, 691,019 states) | — | Georgakopoulos–Panagiotis (2023): `0.2522` |
| $\mathrm{BCC}$ Bond | **`3137/20000 = 0.15685`** (`M=8`, 112,234 states) | **`274541/1000000 = 0.274541`** | Lower $1/\mu \approx 0.15313$; Upper Yu–Wierman (2021): `0.292893` |
| $\mathrm{FCC}$ Bond | **`259/2500 = 0.10360`** (`M=6`, 32,835 states) | **`9667/50000 = 0.193340`** | Lower $1/\mu \approx 0.09963$; No-fiber upper: `0.228325` |
| $\mathbb{Z}^4$ Bond | **`2997/20000 = 0.14985`** (`M=9`, 126,348 states) | **`274541/1000000 = 0.274541`** | Lower $1/\mu \approx 0.14762$; No-fiber $\mathbb{T}(1,1,2)$: `0.278744` |
| $D_4$ (4D FCC) Bond | — | **`25369/250000 = 0.101476`** | 19-vertex 2D $\mathbb{T}$-fiber tree (0 truncation); No-fiber: `0.132571` |
| $\mathbb{Z}^5, \mathbb{Z}^6, \mathbb{Z}^7, \mathbb{Z}^8$ Bond | — | `0.228326`, `0.192100`, **`0.166659`**, **`0.148245`** | Anisotropic & 1D-fiber $\mathbb{T}$ projections |
| $\mathbb{Z}^d$ Asymptotic Quotient Benchmark | — | $\limsup_{d\to\infty} d\,p_c^{\text{bond}}(\mathbb{Z}^d) \le \mathbf{1.2557}$ | Beats no-fiber $\mathbb{T}$ ceiling `1.27990` (Hara–Slade exact limit is $1/2$) |

## Verification Architecture

1. **Lean 4.36.0 Formalization (`lean/PercolationBounds/`):**
   - Pure `Init`-only (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide` / `Lean.ofReduceBool`).
   - Proves exact `Nat` Collatz–Wielandt sub-eigenvector contraction (`CollatzWielandt.lean`), rebated chord-overlap & injective $(\pm e_x)$ site-witness foundations (`RebatedChords.lean`), constructive finite-poset monotone coupling & exact Kesten–Wierman cubics (`PosetCoupling.lean`), and kernel-checks (`decide`) the 22-state $\mathbb{Z}^3$ bond $M=4$ certificate (`p = 4271/20000`) plus exact $6\times 6$ integer coupling matrices for $\mathrm{BCC}/\mathbb{Z}^4$ and $D_4$ (`KernelCertificates.lean`).
   - Run: `cd lean && lake build && lake env lean -DwarningAsError=true PercolationBounds/AuditAxioms.lean`
2. **Standalone Zero-Float Exact Rational Python Verifier (`scripts/verify_zero_float.py`):**
   - Verified AST-clean `(0 float literals, 0 float() calls, 0 math/numpy/scipy/decimal imports)`.
   - Reconstructs and verifies all 8 upper-bound certificates (exact `Fraction` cubics, 1D couplings, 2D-poset spanning-tree transport flows, 19-vertex depth-2 tree polynomial, Taylor-certified Borel asymptotic coupling), independently rebuilds the 22-state $O_h$ automaton, and runs adversarial negative controls.
   - Run: `python3 scripts/verify_zero_float.py` and `pytest -W error tests/test_percolation_bounds.py`
3. **Exact `__int128` C++17 Lower-Bound Certifier (`cpp/certify_lower_bounds.cpp`):**
   - Enumerates the **complete** canonical state space $S_{\mathrm{all}}$ (including cul-de-sac initial $M$-step windows) via DFS with transition closure assertions, and verifies every row of the exact integer Collatz–Wielandt inequality in 128-bit integer arithmetic (`exact_violations = 0`).
   - Run: `g++ -O3 -fopenmp cpp/certify_lower_bounds.cpp -o certify_lower_bounds && ./certify_lower_bounds`

## License

Released under the [MIT License](LICENSE).
