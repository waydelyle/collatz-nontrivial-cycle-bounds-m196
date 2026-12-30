# Rigorous Nontrivial Cycle Bounds for the `3n + 1` Problem up to `m <= 196`

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Self-contained computer-assisted exclusion of nontrivial positive primitive `m`-cycles of the shortcut Collatz (`3n + 1`) map for all **`1 <= m <= 196`** (`m >= 197`), conditional only on David Barina's (2025) computational convergence verification `n <= 2^71`.

**Author:** Wayde Lyle (ORCID: [`0009-0002-3379-4540`](https://orcid.org/0009-0002-3379-4540), Independent, Isle of Man)

---

## Attribution & Original Contributions

This work builds directly on the multi-peak auxiliary polynomial, `n = 2, 3` Wronskian rank-factorization, `z_i` crossing-potential, `H_0 = 9,283,000` height anchor, `q_43` unimodular lattice endgame, and 6-branch terminal partition architecture introduced by **Qiyuan (Alex) Gu** ([`doi:10.5281/zenodo.25225225`](https://doi.org/10.5281/zenodo.25225225), 15 Dec 2026, `m <= 169`) and **Chris Reichelt** (`collatz-verified-extensions/cycle_global`, 2 Dec 2026, `m <= 137`), as well as the Salikhov Pade framework of **Sadeghi, Ma, and Pasumarthi** (`2612.00599v2`) and the `p`-adic interpolation-determinant lineage of **Laurent (1991)** and **Bugeaud & Laurent (1996)**.

Within that framework, this repository contributes the following original advances (requiring **zero external prefix/terminal tables** and **zero external transcendence theorems such as BBM Theorem 6, Rhin, or Laurent** for the main `3n + 1` exclusion):

1. **Self-Contained `3n + 1` Exclusions (`M* = 192 / 193 / 196`):**
   - **Pure prefix + crossings (`M* = 192`):** Locally computed C++20/GMP `92 / 85 / 78` prefix ladders (`+19 / +18 / +16` segments past published `73 / 67 / 62` ladders) + 14 sparse-cover high windows up to height `7,944,440,513` + 158 finite crossing rows (`32,833,964` visited boxes).
   - **Tier 1 (`M* = 193`, zero terminal searches, zero BBM):** Adds our elementary 1-page 3-adic interpolation-determinant incoming-run lemma ([`paper/INCOMING.md`](paper/INCOMING.md), proving `k < 2 * 10^12`).
   - **Tier 2 (`M* = 196`, 100% self-contained, zero BBM/Rhin):** Adds 6 locally replayed C++20/GMP terminal branches (`445,281` classes, **`0` survivors** across **`11,285,555,068` candidates** in `verify_terminal_branches.cpp` and **`10,071,037,453` direct tests** in `terminal_serial_ref.cpp`). Advances **`+27` local minima** past the verified public CAS frontier (`Gu 169`).
2. **Certified Inductive `n = 4, k = 7` Asymptotic Growth Base (`g < 1.33363631`):**
   - Extends Gu's `n = 2, 3` Wronskian rank-factorization inductively to `n = 4` variables with a coordinate-tightened `S_max(|u_i|) = 2 / (1 + |u_i|)` separable tangent envelope.
   - Certified strictly below **`1.33363631`** (`exp(0.230789 * 1.2475) = 1.3336363078...`) in **`36,683` visited boxes** (1024-grid C++20 integer-dual certifier; rejecting `R = 1.2350` at node `25,669`) and independently in **`32,761` visited boxes** (768-bit `flint.arb`), breaking Gu's `1.376657` and the ideal `n = 3` pair/triple barrier `1.33746485`.
3. **Pure `Init`-Only Lean 4.37.1 Algebraic Core & Conditional Abstract-Record Reductions ([`lean/`](lean/)):**
   - **230 named theorems** (`121` explicitly audited in `CollatzCycle/AxiomAudit.lean`), **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, strictly standard Lean axioms only.
   - **Scope note:** Our Lean 4 suite formally verifies the Syracuse/`m`-cycle algebra, reverse 2-adic prefix recurrence, Legendre/determinant arithmetic, unimodular `q_43` chain, Salikhov constants, 6-branch partition, and conditional abstract-record reductions (`no_nontrivial_mcycle_le_192_pure`, `no_nontrivial_mcycle_le_193_tier1`, `no_nontrivial_mcycle_le_196_tier2`). Deriving those records from concrete Collatz orbits above `2^71` and external C++20/GMP/Arb certificates is verified externally. This is distinct in scope from end-to-end Lean 4 orbit proofs (led through Dec 30, 2026 by `jtauber/collatz` at `m <= 134` given `2^71` and `m <= 91` unconditional, `duyvt6663/collatz` at `m <= 129` / `88` unconditional, and Marshall at `m <= 111`).
4. **Controls, Generalized Hypothetical-Floor Screens & Sharpness Witness:**
   - Parameterized single-step screens at hypothetical `n_min > 2^71` for `3n - 1` (`M* = 96`) and `5n + 1` (`M* = 52` under floor `72`; sharper valid floor `log_2(3 * 2^71 + 1)` excludes `53` and moves first survivor to `54, j = 3`), with explicit caveat that `2^71` is verified ONLY for `3n + 1`.
   - Certified 65-digit IVT closure witness for the `3n + 1` continuous-run-length relaxation at `m = 92, K = Q_43` (following `jtauber/collatz` `RESULTS.md`), plus 4 explicit `3n - 1` / `5n + 1` positive cycle controls and 12 hostile negative controls.

---

## Repository Structure

```text
collatz-nontrivial-cycle-bounds-m196/
├── README.md
├── LICENSE                                      (MIT)
├── .zenodo.json                                 (Zenodo release metadata)
├── SHA256SUMS                                   (SHA-256 manifest of all repository files)
├── paper/
│   ├── MANUSCRIPT.md                            (Full technical manuscript)
│   ├── INCOMING.md                              (1-page Elementary Incoming-Run Determinant Lemma)
│   └── PRIOR_ART_CENSUS.md                      (Verified prior-art census through Dec 30, 2026)
├── lean/
│   ├── lean-toolchain                           (leanprover/lean4:v4.37.1)
│   ├── lakefile.toml
│   ├── CollatzCycle.lean
│   └── CollatzCycle/                            (9 pure Init-only Lean 4.37.1 modules, 230 theorems)
├── certificates/
│   ├── certified_summary_m196.json              (Exact integer cut tables, prefix, high windows, analytic bounds)
│   ├── asym_growth_n4_k7_tangent.tar.xz         (768-bit Arb tangent input table for 36,683-box certifier)
│   ├── asym_growth_verified.json                (Asymptotic n=4, k=7 growth base receipts)
│   ├── crossing_rows_verified.json              (158 finite + 1 asymptotic crossing rows)
│   └── terminal_6branch_receipts.json           (Exact 6-branch terminal receipts & source SHA-256s)
├── verification/
│   ├── verifier_patched.py                      (Patched companion verifier with corrected Laurent a_1=1 tails)
│   ├── verify_cuts_arb768.py                    (768-bit Arb cut, Pade, q_43, determinant & crossing verifier)
│   ├── generate_growth_tangents.py              (768-bit Arb generator for n=4, k=7 box certification)
│   ├── verify_growth_n4_k7_boxes.cpp            (C++20 36,683-box integer-dual growth-base verifier)
│   ├── verify_terminal_branches.cpp             (C++20/GMP 6-branch 53-bit checker: 11.29B candidates, 0 survivors)
│   ├── terminal_serial_ref.cpp                  (C++20/GMP 6-branch 52-bit serial reference: 10.07B tests, 0 survivors)
│   ├── verify_generalized_and_ivt.py            (768-bit Arb verifier for 3n-1, 5n+1, IVT m=92 & positive controls)
│   └── run_hostile_controls.py                  (12 hostile negative controls across all proof layers)
└── figures/
    ├── generate_figures.py                      (Reproducible figure generator)
    ├── fig1_historical_mcycle_frontier.png
    ├── fig2_asymptotic_growth_base.png
    ├── fig3_prefix_and_cut_ladder.png
    └── fig4_generalized_and_controls.png
```

---

## Independent Reproduction Guide

### Requirements
- Python 3.10+ with `python-flint >= 0.9.0`, `matplotlib`, `numpy`
- C++20 compiler (`g++` or `clang++`) with GMP (`libgmp`, `libgmpxx`)
- Lean `4.37.1` (`elan` / `lake`)

### 1. Verify File Integrity
```bash
shasum -a 256 -c SHA256SUMS
```

### 2. Run All Python / 768-bit Arb Verifiers & 12 Hostile Controls
```bash
python3 verification/verifier_patched.py --self-test
python3 verification/verify_cuts_arb768.py
python3 verification/verify_generalized_and_ivt.py
python3 verification/run_hostile_controls.py
```

### 3. Verify the `n = 4, k = 7` Growth Base (`36,683` Boxes, `g < 1.33363631`)
```bash
g++ -O3 -std=c++20 verification/verify_growth_n4_k7_boxes.cpp -o verify_boxes
tar -xJf certificates/asym_growth_n4_k7_tangent.tar.xz
./verify_boxes < tangent.in
rm -f verify_boxes tangent.in
```

### 4. Compile & Replay C++20/GMP Terminal Branches
```bash
# Example on macOS with Homebrew GMP (omit -I/-L on standard Linux paths)
g++ -O3 -std=c++20 -I/opt/homebrew/include -L/opt/homebrew/lib \
    verification/verify_terminal_branches.cpp -lgmpxx -lgmp -o term53
# Fast branches 5 & 6 finish in < 1.5s; omit argument to replay all 6 branches (~3 min):
./term53 5
./term53 6
rm -f term53
```

### 5. Build Lean 4.37.1 Suite & Verify Axiom Footprint
```bash
cd lean
lake build
lake env lean -j1 CollatzCycle/AxiomAudit.lean
```

### 6. Regenerate All 4 Figures
```bash
python3 figures/generate_figures.py
```

---

## Citation

If you build on this repository, please cite both this dataset and the foundational works by Gu (2026) and Reichelt (2026) documented in [`paper/MANUSCRIPT.md`](paper/MANUSCRIPT.md) and [`paper/PRIOR_ART_CENSUS.md`](paper/PRIOR_ART_CENSUS.md).
