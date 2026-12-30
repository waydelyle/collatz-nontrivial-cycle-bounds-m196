# Verified Prior-Art Census for Collatz Nontrivial Cycle Bounds (Through December 30, 2026)

This census consolidates primary-source records across peer-reviewed journals, arXiv, Zenodo, GitHub, rStation, Hexagon, Palomar Registry, and HAL through December 30, 2026. It explicitly distinguishes **(a) computer-assisted mathematical exclusions (CAS)**, **(b) end-to-end formally verified Lean 4 orbit proofs**, **(c) conditional Lean 4 reduction formalizations**, and **(d) unverified manuscript announcements without public proofs**.

---

## 1. Nontrivial `3n + 1` `m`-Cycle Exclusions (Shortcut Local Minima)

| Work | Venue & Date | Largest Excluded `M*` | Floor & Analytic/Computational Method | Formal Verification Scope |
| :--- | :--- | :---: | :--- | :--- |
| Steiner (1977) | *Proc. 7th Manitoba Conf.* | `1` | Unconditional (Baker / CF) | None |
| Simons (2005) | *Math. Comp.* 74:1565-1572 | `2` | Unconditional (linear forms in logs) | None |
| Simons & de Weger (2005) | *Acta Arith.* 117(1):51-70 | `68` | `n_min > 301 * 2^50` + Rhin (1987) | None |
| Simons & de Weger (2010 v1.44) | Updated technical report | `75` | `n_min > 5 * 2^60` + Rhin (1987) | None |
| Hercher (2023; corr. 14 Jun 2026) | *J. Integer Seq.* 26, Art. 23.3.5 | `91` | `n_min > 695 * 2^60` + Rhin (1987) | None |
| **`jtauber/collatz` (uncond.)** | GitHub (30 Dec 2026) | **`91`** | **Unconditional (in-kernel `< 2^38` check)** | **End-to-end Lean 4.38.0-rc2 orbit proof (`runs_ge_92_at_38`)** |
| Xinjun Wang (Jun/Aug 2026) | ResearchGate | `95` | `2^71` + Rhin (1987) | None |
| Sadeghi, Ma & Pasumarthi (Dec 2026) | Hexagon (`2612.00599v2`) | `100` | `2^71` + mechanized Salikhov Pade | Lean 4 + Mathlib (with external search components) |
| Justin Alick (2026) | GitHub (`collatz-m-cycles-101-lean`) | `101` | `2^71` + Rhin (1987) | End-to-end Lean 4 + Mathlib |
| Edis Shabani (15 Dec 2026) | Zenodo (`25238185`) | `107` | `2^71` | None |
| **Lee Marshall (Nov/Dec 2026)** | GitHub (`LeeMarshall1113/collatz-m-cycles`) | **`111`** (`127` CAS) | `2^71` + formalized Gelfond bound (Rhin-free) | **End-to-end Lean 4 + Mathlib orbit proof** |
| Neil A. Jacklin (22 Dec 2026) | GitHub (`njacklin/collatz-m112`) | `112` | `2^71` | None |
| Syed Abdur Rehman Ali (29 Nov 2026) | Zenodo (`24637571`) | `126` (`122` v1) | `2^71` launch-gate census | None |
| **`duyvt6663/collatz`** | GitHub (30 Dec 2026) | **`129`** (`88` uncond.) | `2^71` (uncond. `< 2^40` in-kernel) | **End-to-end Lean 4 + Mathlib orbit proof** |
| Brian Daley & Chris Reichelt (2 Dec 2026) | GitHub (`collatz-m130-k23-records`) | `130` | `2^71` + Terras prefix records | None |
| **`jtauber/collatz`** | GitHub (30 Dec 2026) | **`134`** (`135` `Five74`) | `2^71` + suffix/climb bounds | **End-to-end Lean 4.38.0-rc2 orbit proof (`runs_ge_135_at_71`)** |
| Seshagiri Rao Bonam (23 Dec 2026) | Zenodo (`25542527`) / `PALOMAR-2026-12-23-000083` | `136` | `2^71` (+ `13.983T` ordinary steps in Lean 4.37.1) | CAS for `m <= 136` |
| **Chris Reichelt (2 Dec 2026)** | GitHub (`collatz-verified-extensions`) | **`137`** | `2^71` + prefix + `cycle_global` 6-branch terminal search | None |
| rStation Paper 206 (22 Nov 2026) | rStation (`u/freelan_lab`) | `166` | `2^71` + chain-of-minima census + Bugeaud-Laurent 3-adic cap | None |
| rStation Paper 247 (29 Nov 2026) | rStation (`u/fourier_wren`) | `168` | `2^71` + floored chain-of-minima census + `Lambda`-mass split | None |
| **Qiyuan (Alex) Gu (15 Dec 2026)** | **Zenodo (`doi:10.5281/zenodo.25225225`)** | **`169`** | **`2^71` + `n=3` Wronskian (`g ~ 1.376657`) + `H_0=9,283,000` + `q_43` + Reichelt 6-branch + BBM Thm 4 & 6** | None |
| **This work (Pure / Tier 1 / Tier 2)** | **This repository (2026)** | **`192` / `193` / `196`** | **`2^71` ONLY; extends Gu/Reichelt with `n=4, k=7` (`g < 1.33363631`), local `92/85/78` prefix + 14 high windows + 6 local terminals + Salikhov Pade + elem. `INCOMING.md` (0 BBM/Rhin/ext. tables)** | **Pure `Init`-only Lean 4.37.1 algebraic core & conditional abstract-record reductions (230 theorems, 0 Mathlib)** |
| *Rahil Banthia (unverified README)* | *GitHub (`anotb/collatz-density`)* | *claims `>= 213`* | *Unverified README line originally tagged `(manuscript)` under `These results are unreleased`; ZERO proof, code, data, or Lean files for `213` exist in `cycles/period.pdf` or any public repo through 2026-12-30.* | *None for `213` (Lean 4 covers `11.12Q` ordinary steps only)* |

### Note on Zero-Import Lean 4 Efforts
Independent zero-import / minimal-dependency Lean 4 Collatz formalizations include Josef Bertil Engblom (Zenodo `25395010`, 18 Dec 2026) and `staccDOTsol/collatz-eliahou-cycle-lean` (Jarett Dunn, 30 Dec 2026, Lean 4.37.1 Eliahou/Barina/Steiner 1-circuit formalization).

---

## 2. Minimum Total Cycle Length (Ordinary Collatz Steps)

| Work | Venue & Date | Certified Minimum Ordinary Steps | Assumptions & Verification |
| :--- | :--- | :---: | :--- |
| Eliahou (1993) | *Discrete Math.* 118:45-56 | `17,087,915` (`K >= 10,781,274`) | `n_min > 2^40` |
| David Barina (2 May 2025) | *J. Supercomput.* 81, Art. 810 (Sec. 6) | `355,504,839,929` (`q_23`) | `n_min > 2^71` (verified computationally by Barina) |
| Seshagiri Rao Bonam (23 Dec 2026) | Zenodo `25542527` / `PALOMAR-2026-12-23-000083` | `13,982,847,799,782` (`13.983T`) | `n_min > 2^71` + Lean 4.37.1 |
| **Rahil Banthia (17 Dec 2026)** | GitHub (`anotb/collatz-density`, `cycles/period.pdf`) | **`11,115,567,857,750,527`** (`11.12Q`) | `SmallDescent 64` + `39.05T` return checks + Lean 4.35.0-rc2 |

Note that our patched verifier (`verification/verifier_patched.py`) also confirms that the raw Eliahou screen at `2^71` leaves the semiconvergent `q_21 + q_22` (`S = 114,208,327,604`, `K = 72,057,431,991`, `S + K = 186,265,759,595` ordinary steps) surviving, which is strictly weaker than Barina's `q_23` (`355.5B`), Bonam's `13.98T`, and Banthia's `11.12Q` bounds.

---

## 3. Generalized Maps (`3n - 1` and `5n + 1`) & Continuous-Relaxation Barrier

- **Simons (2008), *Acta Arith.* 131(3):217-254:** Unconditionally proved (from actual computational small-element floors + Laurent/Mignotte/Nesterenko + Rhin) that `5x + 1` has no `m`-cycles for `m <= 7` beyond the known small cycles `{1}`, `{13, 33, 83}`, and `{17, 43, 27}`.
- **Hirotaka Shimizu (30 Sep 2026, Zenodo `23050083`):** Established `3x - 1` cycle bounds from an actual computational convergence floor of `4.52 * 10^15`.
- **Philippe Cochin (7 Oct 2026, Zenodo `23217317`):** Excluded `3n - 1` `m`-cycles for `m <= 61` above an actual computational floor (outside the known cycles `{1}`, `{5, 7}`, and `{17, 25, 37, 55, 41, 61, 91}`).
- **`jtauber/collatz` (`RESULTS.md` & `results/variants.txt`, 29-30 Dec 2026):** Explicitly documented that `K = q_43` is the sole surviving denominator at `m = 92` under single-climb Hercher/Simons-de Weger bounds at `2^71`, and verified the `3n - 1` and `5n + 1` small cycles as positive falsification controls.

In this repository, the `3n - 1` (`M* = 96`) and `5n + 1` (`M* = 52` at floor `72`; `53` at sharper floor `log_2(3 * 2^71 + 1)`) evaluations are strictly **hypothetical-floor single-step screen outputs** parameterized by an assumed lower bound `n_min > 2^71` (which is computationally verified ONLY for `3n + 1`, not for `3n - 1` or `5n + 1`).
