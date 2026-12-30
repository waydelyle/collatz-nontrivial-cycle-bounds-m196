# Rigorous Nontrivial Cycle Bounds for the 3n + 1 Problem up to m <= 196, Certified n = 4 Asymptotic Growth Base g < 1.33363631, and Elementary Incoming-Run Determinant Lemma

**Author:** Wayde Lyle (ORCID: `0009-0002-3379-4540`, Independent, Isle of Man)
**Date:** 2026-12-30
**Repository:** `waydelyle/collatz-nontrivial-cycle-bounds-m196`

---

## Abstract

Assuming only David Barina's (2025) computational verification that every positive integer `n <= 2^71` converges to `1` under the Collatz (`3n + 1`) map, we establish a self-contained computer-assisted proof that **no nontrivial positive primitive `m`-cycle of the shortcut `3n + 1` map (having `m` maximal ascending odd runs / local minima in its least period) exists for any `1 <= m <= 196`** (`m >= 197`).

Building directly upon the multi-peak auxiliary polynomial, `n = 2, 3` Wronskian rank-factorization, `z_i` crossing-potential, `H_0 = 9,283,000` height anchor, `q_43` unimodular lattice endgame, and 6-branch terminal partition architecture introduced by **Qiyuan (Alex) Gu** (`m <= 169`, 15 Dec 2026, `doi:10.5281/zenodo.25225225`) and **Chris Reichelt** (`m <= 137`, 2 Dec 2026, `cycle_global/verified_137.json`), we advance the verified public computer-assisted exclusion frontier by **`+27` local minima** past Gu (`169`) and by **`+105` local minima** past Christian Hercher's refereed *Journal of Integer Sequences* theorem (`m <= 91`, 2023; corrigendum 14 Jun 2026). Through December 30, 2026, our prior-art census distinguishes computer-assisted exclusions from end-to-end formally verified Lean 4 orbit proofs (led by `jtauber/collatz` at `m <= 134` given `2^71` and `m <= 91` unconditional, `duyvt6663/collatz` at `m <= 129` / `88` unconditional, and Lee Marshall at `m <= 111`), and explicitly notes Rahil Banthia's (`anotb/collatz-density`) unverified README announcement of `>= 213` local minima (for which no proof, code, data, or Lean files appear in `cycles/period.pdf` or any public repository).

Our computer-assisted exclusion requires **no external prefix/terminal computational tables and no external transcendence theorems**, contributing five original advances:
1. **Elementary Incoming-Run Determinant Lemma (`paper/INCOMING.md`):** Working in the `p`-adic interpolation-determinant lineage of **Laurent (1991)** and **Bugeaud & Laurent (1996)**, we prove `k < 2 * 10^{12}` for any cycle arc ending at an odd minimum `1 < y < 2^{247}` with `ell < 12 * 10^{40}` using only finite polynomial interpolation, Sylvester resultant rank counting, the finite binomial theorem, and Legendre's 3-adic bound `v_3(n!) <= n/2`. This eliminates reliance on Bennett-Bugeaud-Mignotte (2012, Theorem 6), while we also independently verify `M* = 196` under the BBM Theorem 6 charge.
2. **Self-Contained Salikhov Pade Linear-Form Bound:** Adapting the mechanized Salikhov Pade framework of Sadeghi, Ma, and Pasumarthi (`2612.00599v2`, 2026), we eliminate reliance on Rhin (1987) and Laurent (2008) for the main `3n + 1` exclusion theorem.
3. **Locally Computed C++20/GMP Prefix, High-Window, and Terminal Certificates:** We independently compute 24 prefix blocks yielding **`92 / 85 / 78` segments** from heights `86 / 158 / 247` up to `9,282,976` (advancing `+19 / +18 / +16` segments past the published `73 / 67 / 62` reference ladders), **14 sparse-cover two-rise high windows** up to height `7,944,440,513`, and all **6 terminal exclusion branches** (`445,281` progression classes, **`0` survivors** across both `11,285,555,068` candidates / `3,773,921,295` nodes in our 53-bit checker and `10,071,037,453` direct tests / `4,094,159,622` nodes in our 52-bit serial reference). Without terminal searches, we certify **`M* = 192`** (pure prefix + crossings) and **`M* = 193`** (Tier 1: adding only the elementary incoming determinant lemma).
4. **Inductive `n = 4, k = 7` Asymptotic Growth Base (`g < 1.33363631`):** Extending Gu's `n = 2, 3` Wronskian rank-factorization inductively to `n = 4` variables, keeping row-derivative loss `r M` inside `(J - r M - j omega_n)_+`, and combining a separable tangent envelope with `S_max(|u_i|) = 2 / (1 + |u_i|)`, we certify `g = exp(0.230789 * 1.2475) = 1.3336363078... < 1.33363631` (independently verified in **`36,683` visited boxes** via C++20 integer-dual certification and **`32,761` visited boxes** in 768-bit `flint.arb`), strictly below Gu's `exp(0.319658) ~ 1.376657` and the ideal `n = 3` pair/triple barrier `exp(0.230789 * 2^{1/3}) = 1.33746485`.
5. **Pure `Init`-Only Lean 4.37.1 Algebraic Core & Conditional Abstract-Record Reductions (`lean/`):** With **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and **standard axioms only** across **230 named theorems** (**121** explicitly listed in `CollatzCycle/AxiomAudit.lean`), we formally prove the Syracuse & `m`-cycle block algebra, Simons-de Weger `Nat` product identity, multi-rise reverse 2-adic affine recurrence and sparse first-rise shortening (`PrefixRecurrence.lean`), Legendre's 3-adic bound and incoming-determinant arithmetic (`IncomingDeterminant.lean`), unimodular `q_39 / q_41 / q_43` convergent chain, Salikhov binomial/subinterval inequalities, exact gate-interval & 6-branch partition, generalized cycle witnesses, and conditional abstract-record reductions `no_nontrivial_mcycle_le_192_pure`, `no_nontrivial_mcycle_le_193_tier1`, and `no_nontrivial_mcycle_le_196_tier2`. **Explicit Scope:** These Lean 4 theorems formalize conditional reductions from abstract cut/transfer records; constructing those records from concrete Collatz orbits and external C++20/GMP/Arb certificates remains externally verified.

As secondary controls, we also evaluate parameterized hypothetical-floor single-step screens for `3n - 1` (`M* = 96` at assumed `n_min > 2^71`) and `5n + 1` (`M* = 52` under floor `log_2(3t+1) >= 72`, noting that the sharper valid floor `log_2(3 * 2^71 + 1) ~ 72.585` excludes `m = 53` and moves the first survivor to `m = 54, j = 3`), explicitly emphasizing that `2^71` is computationally verified ONLY for `3n + 1`, verify all 4 explicit small nontrivial cycles as positive controls, and certify a 65-digit IVT continuous-relaxation sharpness control at `m = 92, K = Q_43` (following `jtauber/collatz` `RESULTS.md`).

---

## 1. Prior-Art Comparison Through December 30, 2026

Full primary-source citations and provenance notes appear in [PRIOR_ART_CENSUS.md](PRIOR_ART_CENSUS.md).

| Work | Venue & Date | Certified / Announced `M*` | Floor & Method | Formal Verification Scope |
| :--- | :--- | :---: | :--- | :--- |
| Steiner (1977) | *Proc. 7th Manitoba Conf.* | `1` | Unconditional (Baker / CF) | None |
| Simons (2005) | *Math. Comp.* 74 | `2` | Unconditional (linear forms) | None |
| Simons & de Weger (2005 / 2010 v1.44) | *Acta Arith.* 117 / updated PDF | `68` / `75` | `301 * 2^50` / `5 * 2^60` + Rhin (1987) | None |
| Hercher (2023; corr. 14 Jun 2026) | *J. Integer Seq.* 26 | `91` | `695 * 2^60` + Rhin (1987) | None |
| **`jtauber/collatz` (uncond.)** | GitHub (30 Dec 2026) | **`91`** | **Unconditional (`< 2^38` in-kernel)** | **End-to-end Lean 4.38.0-rc2 orbit proof** |
| Xinjun Wang (Jun/Aug 2026) | ResearchGate | `95` | `2^71` + Rhin | None |
| Sadeghi, Ma & Pasumarthi (Dec 2026) | Hexagon (`2612.00599v2`) | `100` | `2^71` + Salikhov Pade | Lean 4 + Mathlib (with external search) |
| Justin Alick (2026) | GitHub (`collatz-m-cycles-101-lean`) | `101` | `2^71` + Rhin (1987) | End-to-end Lean 4 + Mathlib |
| **Lee Marshall (Nov/Dec 2026)** | GitHub (`LeeMarshall1113/collatz-m-cycles`) | **`111`** (`127` CAS) | `2^71` + formalized Gelfond bound | **End-to-end Lean 4 + Mathlib orbit proof** |
| **`duyvt6663/collatz`** | GitHub (30 Dec 2026) | **`129`** (`88` uncond.) | `2^71` (uncond. `< 2^40` in-kernel) | **End-to-end Lean 4 + Mathlib orbit proof** |
| Brian Daley & Chris Reichelt (2 Dec 2026) | GitHub (`collatz-m130-k23-records`) | `130` | `2^71` + Terras prefix records | None |
| **`jtauber/collatz`** | GitHub (30 Dec 2026) | **`134`** (`135` `Five74`) | `2^71` + suffix/climb bounds | **End-to-end Lean 4.38.0-rc2 orbit proof** |
| Seshagiri Rao Bonam (23 Dec 2026) | Zenodo `25542527` / `PALOMAR-2026-12-23-000083` | `136` | `2^71` (+ `13.983T` ordinary steps in Lean) | CAS for `m <= 136` |
| **Chris Reichelt (2 Dec 2026)** | GitHub (`collatz-verified-extensions`) | **`137`** | `2^71` + prefix + `cycle_global` 6-branch | None |
| rStation Paper 206 (22 Nov 2026) | rStation (`u/freelan_lab`) | `166` | `2^71` + chain-of-minima census + Bugeaud-Laurent | None |
| rStation Paper 247 (29 Nov 2026) | rStation (`u/fourier_wren`) | `168` | `2^71` + floored chain-of-minima census + `Lambda`-mass split | None |
| **Qiyuan (Alex) Gu (15 Dec 2026)** | **Zenodo (`doi:10.5281/zenodo.25225225`)** | **`169`** | **`2^71` + `n=3` Wronskian (`1.3767`) + `H_0` + `q_43` + Reichelt 6-branch + BBM Thm 4 & 6** | None |
| **This work: Pure** | This repository (2026) | **`192`** | `2^71` ONLY (local prefix + crossings; 0 external tables/BBM/Rhin) | Pure `Init`-only Lean 4.37.1 conditional reduction |
| **This work: Tier 1** | This repository (2026) | **`193`** | `2^71` ONLY + elem. `INCOMING.md` (0 terminals/BBM/Rhin) | Pure `Init`-only Lean 4.37.1 conditional reduction |
| **This work: Tier 2** | This repository (2026) | **`196`** | `2^71` ONLY + elem. `INCOMING.md` + 6 local terminal branches (0 external tables/BBM/Rhin) | Pure `Init`-only Lean 4.37.1 conditional reduction |
| *Rahil Banthia (unverified README)* | *GitHub (`anotb/collatz-density`)* | *claims `>= 213`* | *Unverified manuscript claim; ZERO proof/code/data for `213` in `cycles/period.pdf` or public repos* | *None for `213`* |

*Note on minimum total cycle length (ordinary Collatz steps):* David Barina (*J. Supercomput.*, 2 May 2025, Sec. 6) established `355,504,839,929` ordinary steps (`q_23`) from `n_min > 2^71` (note that our patched verifier confirms the naive Eliahou screen leaves `q_21 + q_22` = `186,265,759,595` steps surviving). In December 2026, minimum ordinary cycle length was advanced to **`13,982,847,799,782`** (`13.983T`) by Seshagiri Rao Bonam (`PALOMAR-2026-12-23-000083`, 23 Dec 2026) and to **`11,115,567,857,750,527`** (`11.12Q`) in Lean 4 by Rahil Banthia (`anotb/collatz-density`, `cycles/period.pdf`, 17 Dec 2026, conditional on `SmallDescent 64` and `39.05T` return checks).

![Verified Public Collatz m-Cycle Bounds Through Dec 2026](../figures/fig1_historical_mcycle_frontier.png)

---

## 2. Mathematical Architecture of the `M* = 196` Exclusion

### 2.1 Cycle Equations & Inter-Block 2-Adic Diophantine Structure
Let a nontrivial primitive positive `m`-cycle of the shortcut Collatz map (`n -> (3n+1)/2` if odd, `n/2` if even) have `m` local minima `t_0, ..., t_{m-1} > 2^{71}`, `m` local peaks `s_0, ..., s_{m-1}`, ascending lengths `k_j >= 1`, and descending halvings `l_j >= 1`, with `K = sum k_j`, `L = sum l_j`, `S = K + L`. Writing `h_j = log_2(t_j + 1)`, `delta = log_2(3)`, `alpha = delta - 1`:
- `t_j + 1 = c_j * 2^{k_j}` (`c_j >= 1` odd), `s_j + 1 = c_j * 3^{k_j}`, `s_j = 2^{l_j} * t_{j+1}`,
- **Inter-block Diophantine identity:** `c_{j+1} * 2^{k_{j+1} + l_j} + 1 = c_j * 3^{k_j} + 2^{l_j}` (formally proved in `lean/CollatzCycle/MBlock.lean`),
- **Exact Simons-de Weger product identity:** `2^{K+L} * prod (t_j (s_j + 1)) = 3^K * prod ((t_j + 1) s_j)` (formally proved in pure `Nat` in `MBlock.lean`), giving:
  `0 < Lambda = S * ln 2 - K * ln 3 = sum_{j=0}^{m-1} (ln(1 + 1/t_j) - ln(1 + 1/s_j)) < sum_{j=0}^{m-1} 1/t_j`.

### 2.2 Inductive `n = 4` Multi-Peak Auxiliary Polynomial & Sub-`n = 3` Growth Base
**Attribution of Foundation:** The multi-peak crossing-potential framework -- specifically the height anchor `H_0 = 9,283,000`, the potential `z_i = ln h_i + beta * Q_i`, the normalized coordinates `(T_i, rho_i, A_i, B_i, S_i, u_i, v_i, L_i)`, the simplex-supported auxiliary polynomial `P(X_1, ..., X_n)` vanishing at `0` and `(-1, ..., -1)`, the bivariate Sylvester resultant bound (`n = 2`), and the `n = 3` Wronskian rank-factorization + RREF stabilization + Gauss content clearing + trapezoidal integral inversion (`beta = 0.2308`, certifying `g <= exp(0.319658) ~ 1.376657`) -- originates in **Qiyuan (Alex) Gu** (`doi:10.5281/zenodo.25225225`, 15 Dec 2026, Sections 2, 4, and 5).

**Original Advances in This Work:** Extending Gu's framework to break past the ideal `n = 3` pair/triple barrier `exp(0.230789 * 2^{1/3}) = 1.33746485`, we introduce three analytical improvements:
1. **Inductive `n = 4` Wronskian Rank-Factorization Nonvanishing:** We extend Gu's `n = 3` RREF stabilization and disjoint-variable content-clearing factorization inductively to `n = 4` variables, keeping the row-derivative loss `r M` **inside** the positive part `(J - r M - j omega_n)_+`, which permits unconditional trapezoidal-dominated integral inversion for all `C_n >= 0` with explicit small error constants `B_3 = 1.48998e-9` and `B_4 = 6.87607e-5`.
2. **Coordinate-Tightened Separable Tangent Envelope (`n = 4, k = 7`):** Replacing `prod rho_i` by `1 + sum_{i=1}^4 (rho_i - 1) <= (e^{a-1}/a) * prod exp(a (rho_i - 1))` coupled with the coordinate upper bound `S_max(|u_i|) = 2 / (1 + |u_i|)` and tightened `beta = 0.230789` certifies `R = 1.2475`, giving an asymptotic per-step growth base of **`exp(0.230789 * 1.2475) = 1.3336363078149879... < 1.33363631`**. This certificate is verified both by our 1024-grid C++20 integer-dual branch-and-bound checker (`verification/verify_growth_n4_k7_boxes.cpp`: **`36,683` visited nodes** including non-leaves, strictly rejecting `R = 1.2350` at node `25,669`) and by 768-bit `flint.arb` subdivision (`32,761` visited nodes including non-leaves, rejecting `R = 1.210, 1.238`). By contrast, a local `n = 5` Wronskian central point (`u = 0`) evaluation yields **`1.32813520059`** (reported strictly as a local point reference, not a global five-variable box bound).
3. **Finite Unequal-Separation Crossing Certificates:** Across **158 finite crossing rows** at `beta = 0.23079` (`32,833,964` visited nodes, plus `32,761` visited nodes for the 768-bit Arb asymptotic row = `32,866,725` total visited nodes; zero built-in Python `min`/`max` calls receiving `arb`), assigning the improved `b/2 - 2*beta` separation to triple `(0, 2, 3)` and dense gap-dependent `k = 4, 5, 6` rows compresses the finite crossing sums `U(n)` across the active regime `Delta in [20, 32]`.

![Certified Multi-Peak Asymptotic Per-Step Growth Base Progression](../figures/fig2_asymptotic_growth_base.png)

### 2.3 Self-Contained C++20/GMP Prefix Ladder (`92 / 85 / 78`) & 14 High Windows
**Attribution of Foundation:** The Terras prefix-ladder strategy and `H_0 = 9,283,000` anchor follow **Daley & Reichelt** (`collatz-m130-k23-records`, 2 Dec 2026), **Marshall** (`collatz-m-cycles`), and **Gu** (`doi:10.5281/zenodo.25225225`, 15 Dec 2026), whose published reference ladders reach `73 / 67 / 62` segments from heights `86 / 144 / 247`.

**Original Advances in This Work:** Reversing the affine recurrence yields the exact 2-adic congruence (`lean/CollatzCycle/PrefixRecurrence.lean`, with cumulative odd steps `k, j, i, ...`):
`H = t_0 + 1 == A_k (1 - 2^l) + 2^l A_j (1 - 2^e) + ... (mod 2^{K + Ltot})`, `A_k = (2/3)^k in Z_2`,
together with the exact sparse first-rise shortening theorem (`0 <= b < k_0`: starting `b` odd steps later shifts every nonempty cumulative odd count down by `b`, scales `H` by `(3/2)^b`, and preserves all subsequent falls). Using locally compiled C++20/GMP meet-in-the-middle searches, 64-bit scaled-product / 96-bit wide-tag CRT 3-rise blocks (`332,429 -> 9,282,976`), and streaming Newton-doubling two-rise inverse windows:
- **Self-contained prefix ladder:** **`92 / 85 / 78`** rises from heights `86 / 158 / 247` (supporting `144` via `158`, gaining `+19 / +18 / +16` segments over the published `73 / 67 / 62` reference ladders) up to `9,282,976 < H_0 = 9,283,000` across 24 blocks (`2` of `r = 7`, `4` of `r = 5`, `4` of `r = 4`, `7` of direct `r = 3`, and `7` of CRT `r = 3`), with total prefix odd-step cost `<= 77,252,990` including gate allowances.
- **14 high-height sparse-cover windows:** Push certified two-rise bounds from `H_0 = 9,283,000` to height **`7,944,440,513`** (`120` cumulative certified segments from `B = 86`).

![Self-Contained C++20/GMP Prefix Ladder and Exact Cut Table](../figures/fig3_prefix_and_cut_ladder.png)

### 2.4 Elementary Incoming-Run Determinant Lemma (Zero BBM Dependency)
**Attribution of Lineage:** Conceptually, bounding the 3-adic exponent `k` in `4^ell == y^{-2} (mod 3^k)` via an evaluation matrix on `(r + ell * s, 4^r y^{-2s})` sits in the `p`-adic interpolation-determinant paradigm of **Michel Laurent (1991)** (*Asterisque* 198-200) and **Yann Bugeaud & Michel Laurent (1996)** (*J. Number Theory* 61(2):311-342). Previously, rStation Paper 206 used Bugeaud-Laurent (1996) and Gu (2026) used Bennett-Bugeaud-Mignotte (2012, Theorem 6) (`k < 10^9`).

**Original Elementary Packaging (`paper/INCOMING.md`):** We package a self-contained 1-page elementary proof that any cycle arc ending at an odd minimum `1 < y < 2^{247}` with `ell < 12 * 10^{40}` satisfies `k < 2 * 10^{12}`, requiring **zero** `p`-adic transcendence theorems:
- Set `A = 2 * 10^9`, `B = 1000`, `N = A*B = 2 * 10^{12}`, `R = 8 * 10^7`, `S = 4 * 10^5`, and evaluate `X^i Y^j` (`0 <= i < A, 0 <= j < B`) on `X = r + ell*s`, `Y = 4^r y^{-2s}` (`0 <= r < R, 0 <= s < S`).
- Translated Sylvester resultant counting bounds the grid zeros of any nonzero `(A, B)`-bidegree polynomial by `A + B + sqrt(8 R S A B) < R S`, proving full row rank `N` (margin `(RS - A - B)^2 - 8RSN = 511,872,003,936,004,000,001,000,000 > 0`).
- Expanding a nonzero `N x N` determinant via `Y == 4^X (mod 3^N)` and Legendre's bound `v_3(n!) <= n/2` gives 3-adic valuation `>= val_lb = N(N-1)/4 - N(A-1)/2 = 998,000,000,000,500,000,000,000`, whereas clearing column denominators by `y^{2s(B-1)}` yields a nonzero integer determinant of base-2 log magnitude `< bits = N(41 + 156 A + (2R + 494 S) B) = 1,339,200,000,082,000,000,000,000`.
- **Clarification of Ratios:** Relative to the exact valuation denominator `log_2(3) * val_lb`, the ratio is **`bits / (log_2(3) * val_lb) = 0.84663439 < 1`**; using the elementary multiplier `3/2` from `3^2 > 2^3` (as formalized in `lean/CollatzCycle/IncomingDeterminant.lean`), the ratio is **`2 * bits / (3 * val_lb) = 0.89458918 < 1`**. Both are strictly below `1`, contradicting `3^{val_lb} <= |D| < 2^{bits}`.

### 2.5 Unimodular Lattice Endgame & Local 6-Branch Terminal Replay
**Attribution of Foundation:** The `q_43` unimodular lattice endgame (`P, Q, W, J = Q S - P K`, `a in {1, 2}`, `rho <= 3 - a`) and the exact 6-branch terminal partition `(a, rho, e)` with the `x_{-2} >= 2^{92}` split originate in **Chris Reichelt** (`collatz-verified-extensions/cycle_global/verified_137.json`, 2 Dec 2026) and **Qiyuan (Alex) Gu** (`doi:10.5281/zenodo.25225225`, 15 Dec 2026, Section 3, Table 2). Our self-contained Salikhov Pade linear-form bound adapts **Sadeghi, Ma, and Pasumarthi** (`2612.00599v2`, 2026).

**Certified Results (`verification/verify_cuts_arb768.py`):** Using the self-contained Salikhov Pade bound (`-ln Lambda <= (50 (log_2 K + 12) + 20) ln 2`), the geometric cutoff at `m <= 196` gives `K <= 21,385,106,970,291,128,884,675,608,889,689,066,691,126,643` (`~ 2.14 * 10^{43}`), forcing `h_min <= 7,826 < H_0`; the subsequent two-crossing bound then lowers the global ceiling to `K <= 594,551,083,831,959,231,266,378,944,810,660,199,885 < 6 * 10^{40}`. With `P = 325,919,355,854,421,968,365`, `Q = 205,632,218,873,398,596,256`, `W = 77,692,117,359,936,589,403` (`-P*W == 1 mod Q`, `2W < Q`):

| Route | Incoming Charge | Offset `o` | Certified `C(100)` | Certified `C(101)` | Certified `C(103)` | Excluded `M*` | Next Trial (`M* + 1`) Failure |
| :--- | :---: | :---: | ---: | ---: | ---: | :---: | :--- |
| Pure prefix + crossings | `1,020,000,000` (none) | `92` | `197,899,398,054,149,049,343 < Q` | `261,601,187,410,494,170,085` | `460,509,721,211,110,487,663` | **`192`** | `C(101) > Q` |
| Tier 1 (elem. det., 0 terminals) | `2,000,100,000,000` (`INCOMING.md`) | `93` | `197,899,402,052,309,049,343 < Q` | `261,601,191,408,654,170,085` | `460,509,725,209,270,487,663` | **`193`** | `C(101) > Q` |
| Tier 2 (elem. det. + 6 terminals) | `2,000,100,000,000` (`INCOMING.md`) | `93` | `197,899,402,052,309,049,343 < Q` | `261,601,191,408,654,170,085 < 2Q` | `460,509,725,209,270,487,663 < 3Q` | **`196`** | `C(97) > W` and `C(101) > Q` |
| Tier 2 (BBM Thm 6 + 6 terminals) | `1,020,000,000` (BBM `193.4M`) | `93` | `197,899,398,054,149,049,343 < Q` | `261,601,187,410,494,170,085 < 2Q` | `460,509,721,211,110,487,663 < 3Q` | **`196`** | `C(97) > W` and `C(101) > Q` |

In Tier 2 (`M* = 196`), the middle reciprocal budget satisfies `196 / 2^{158} < 6 / 2^{144} < 200 / 2^{144}`, restricting surviving periods to `(K, S) = a*(Q, P)` (`a in {1, 2}`) and span `rho <= 3 - a`. Executing all 6 terminal branches `(a, rho, e)` locally in C++20/GMP (`hard = 11 - a - rho`) yields **zero survivors** in two independent implementations (`certificates/terminal_6branch_receipts.json`):
- **53-bit fractional / 15-leaf checker (`verification/verify_terminal_branches.cpp`):** `445,281` progression classes, `3,773,921,295` search nodes, **`11,285,555,068` direct candidates**, **`0` survivors**.
- **52-bit fractional / 12-leaf serial reference (`verification/terminal_serial_ref.cpp`):** `445,281` progression classes, `4,094,159,622` search nodes, **`10,071,037,453` direct tests**, **`0` survivors** (`204.06 s` summed branch time).

---

## 3. Parameterized Generalized Map Screens (`3n - 1`, `5n + 1`) & Continuous-Relaxation Sharpness Control

**Important Floor & Prior-Art Framing:** For `3n - 1` and `5n + 1`, the threshold `n_min > 2^{71}` is a **hypothetical parameter**, NOT a verified convergence floor (both maps admit explicit small nontrivial cycles, `5n + 1` diverges generically, and published computational exclusions use actual verified small-element floors: **Simons 2008**, *Acta Arith.* 131(3):217-254 proved `m <= 7` for `5x + 1`; **Hirotaka Shimizu**, Zenodo `23050083`, Sep 2026 analyzed `3x - 1` at `4.52 * 10^{15}`; **Philippe Cochin**, Zenodo `23217317`, Oct 2026 proved `m <= 61` for `3n - 1`). We present these screens strictly as parameterized sensitivity benchmarks and falsification controls (`verification/verify_generalized_and_ivt.py`, 768-bit `flint.arb` + Laurent 2008 Cor. 2 infinite tails):
- **`3n - 1` (at assumed `n_min > 2^{71}`):** `M* = 96` (`226` Stern-Brocot side records through `10^{30}`, `tail_ratio = 3.874e-6`, first relaxed survivor at `m = 97, K = 127,940,101,513,462,006,853, j = 8`).
- **`5n + 1` (at assumed `n_min > 2^{71}`):** With the conservative floor `log_2(3t + 1) >= 72`, the first survivor of the stated screen occurs at `m = 53, K = 427,478,890,695,834,754,646, j = 2` (`M* = 52`, `122` side records, `tail_ratio = 1.668e-6`). **Qualification:** This `m = 52` cutoff is NOT a sharp limit under `t > 2^{71}`: retaining the sharper valid floor `log_2(3 * 2^{71} + 1) = 72.5849625007...` removes the `m = 53` survivor (whose `j = 2` height ceiling is `72.120628... < 72.585`, tail ratio `< 3.874e-6`) and shifts the first survivor of that sharpened screen to `m = 54, j = 3`.
- **Certified Continuous-Run-Length Relaxation Sharpness Control (`3n + 1`, `m = 91` / `92`):** As documented in **`jtauber/collatz` `RESULTS.md`** (and Hercher / Simons-de Weger), `K = Q_43` is the sole surviving denominator at `m = 92` under single-climb geometric bounds at `2^{71}`. Complementing that known barrier, we exclude `m <= 91` (`163` records to `10^{30}`, tail `3.873e-7`) and enclose an exact 240-bisection IVT closure witness for the real-run-length relaxation (real `k_j`, integral `K = Q_43, S = P_43, m = 92`) to width `< 2.83 * 10^{-73}` (`< 10^{-65}`): `h_0* = 73.250418429194520660659080129369805288836291482414618940585347634643345726...`.
- **Falsification Positive Controls:** All 4 explicit nontrivial cycles (`3n - 1`: `{5, 7}` and `{17, 25, 37, 55, 41, 61, 91}`; `5n + 1`: `{13, 33, 83}` and `{17, 43, 27}`) survive their respective screens strictly and are proved in Lean 4 `Nat` with empty axiom lists.

![Parameterized M*(n_min) Curves and Falsification Positive Controls](../figures/fig4_generalized_and_controls.png)

---

## 4. Pure `Init`-Only Lean 4.37.1 Formalization Scope & Honest Boundaries

Project directory: [`lean/`](../lean/CollatzCycle.lean) (`leanprover/lean4:v4.37.1`).
- **Build & Axiom Footprint:** Clean `lake build` completes `21/21` jobs with **0 errors**, **0 warnings**, **zero Mathlib**, **zero `sorry`**, and **zero `native_decide`**. Checking all **230 named theorems** (including all **121** listed in [`CollatzCycle/AxiomAudit.lean`](../lean/CollatzCycle/AxiomAudit.lean)) confirms strictly standard Lean axioms only: `51` empty `[]`, `8` `[propext]`, `36` `[propext, Classical.choice]`, and `135` `[propext, Classical.choice, Quot.sound]`.
- **What IS Formally Verified in Lean 4.37.1:**
  1. `Basic.lean` & `MBlock.lean`: Syracuse chains, inter-block Diophantine identity, pure-`Nat` Simons-de Weger product identity, `2^{K+L} > 3^K`, `k_0 >= 2` at global minimum, and `c = 1, k odd => l = 1, k' = 1`.
  2. `PrefixRecurrence.lean`: Exact multi-rise reverse 2-adic affine recurrence and exact sparse first-rise shortening theorem (`0 <= b < k_0`).
  3. `IncomingDeterminant.lean`: Legendre's bound `2 * v3Fact n <= n`, zero-underflow determinant valuation monotonicity, all numerical parameter checks, and the conditional determinant contradiction `R4_incoming_det_impossible`.
  4. `CertEngine.lean`, `LatticeExclusion.lean`, & `GeneralizedCycles.lean`: Unimodular `q_39 / q_41 / q_43` convergent chain, Salikhov binomial & all 49 subinterval inequalities, sorted-cluster span lemma, `RatN` dual LP bounds, and all 4 nontrivial `3n - 1` / `5n + 1` cycle witnesses (empty axiom lists).
  5. `TerminalReduction.lean`: Parameterized cut-ladder, gate-interval schedule, exhaustive 6-branch `(a, rho, e)` partition, all 114 verbatim integer cut-table entries (`C_r4_pure` and `C_r4_elem`), and conditional abstract-record reductions `no_nontrivial_mcycle_le_192_pure`, `no_nontrivial_mcycle_le_193_tier1`, and `no_nontrivial_mcycle_le_196_tier2`.
- **Explicit Scope Boundary (Outside the Lean Kernel):**
  The final three Lean declarations prove `Record -> False` for abstract records (`CycleWithCutLadderGen` and `CycleWithTerminalTransferGen`) given supplied cut-ladder/clustering/transfer fields and, for Tier 2, a separate survivor-free hypothesis `h_no_surv : ∀ br, ¬ Survivor br`. Deriving those records from a concrete periodic Collatz orbit above `2^71` -- including complex-analytic Sylvester/Wronskian proofs, Salikhov integration, `32.87M` crossing boxes, C++20/GMP prefix/high-window ladders, and 6 terminal searches -- is verified externally via 768-bit `flint.arb` and C++20/GMP code, NOT inside the Lean kernel. Accordingly, this Lean 4 suite is a **pure `Init`-only algebraic core and conditional-reduction formalization**, distinct in scope from end-to-end Lean 4 orbit proofs (`jtauber/collatz` `m <= 134` / `91` unconditional, `duyvt6663/collatz` `m <= 129` / `88` unconditional, Marshall `m <= 111`).

---

## 5. Independent Verification, Patched Laurent Tails & Hostile Negative Controls

Every claim in this repository is backed by reproducible scripts in [`verification/`](../verification/) and exact receipts in [`certificates/`](../certificates/):
1. **Patched Companion Verifier (`verification/verifier_patched.py`):** Extends the immutable baseline verifier (baseline SHA-256 `9fe0cfbde747d6524d3cc84d6af004c211cde4363aaa5488158ea071f810d431`) with two corrected Laurent (2008, Cor. 2, Table 1, p. 328) tail justifications replacing `a_1 = ln 2` with the required rational parameter `a_1 = 1` (`2768.503 < 3465.736` at `k = 5001` for Steiner `m = 1` and `3586.656 < 5361.532` at `K = 20000` for Simons `m = 2`, with verified monotonic derivatives), aligns the PC-2 docstring with `1..5000`, and replaces built-in `max()` on `arb` objects in PC-3 with strict interval `.max()`. All 5 positive controls PASS and all 4 hostile negative controls are REJECTED.
2. **768-bit Arb Cut, Incoming-Determinant & Crossing Verifier (`verification/verify_cuts_arb768.py`):** Independently verifies `q_43`, `INCOMING.md` parameters + concrete `fmpz_mat` (`N = 6, 12, 20`) rank/valuation controls, Salikhov Pade cutoff & refined `K` ceiling, all 24 prefix blocks and 14 high windows, full re-integration of all 158 finite crossing rows reproducing `U[0..120]`, exact cut-table agreement with `lean/CollatzCycle/TerminalReduction.lean`, `M* = 192 / 193 / 196` PASS, `M = 197` FAIL (`C(97) > W` and `C(101) > Q`), and the complete 6-branch gate schedule.
3. **Inductive `n = 4, k = 7` Growth-Base Verifier (`verification/generate_growth_tangents.py` + `verification/verify_growth_n4_k7_boxes.cpp`):** Recomputes the 768-bit Arb tangent table (`certificates/asym_growth_n4_k7_tangent.tar.xz`), certifies `R = 1.2475` (`g < 1.33363631`) in **`36,683` visited boxes**, and rejects `R = 1.2350` at node `25,669`.
4. **C++20/GMP 6-Branch Terminal Checkers (`verification/verify_terminal_branches.cpp` & `verification/terminal_serial_ref.cpp`):** Both compile cleanly with C++20 and GMP and reproduce zero survivors across all 6 branches (`certificates/terminal_6branch_receipts.json`).
5. **12 Hostile Negative Controls (`verification/run_hostile_controls.py`) + 2 Lean Kernel Probes:** All 12 Python/C++ hostile mutations (`C(100)+1`, advancing `192/193/196`, tightening `R` to `1.2350`, 3 false cycles, truncated `73.2504` IVT witness, dropped wrapping 96-bit CRT bucket, float64 `q_23` cancellation cheat, dropped parity branch, overclaimed Eliahou bound) and both Lean kernel probes (`C_r4_elem 101 < Q43` rejected by `decide`; injected `axiom counterfeit` caught by `#print axioms`) behave strictly as expected.
