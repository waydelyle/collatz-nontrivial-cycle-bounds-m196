/-
  CollatzCycle/TerminalReduction.lean
  Pure Init-only Lean 4.37.1 formalization (ZERO Mathlib, ZERO sorry,
  ZERO native_decide, standard axioms only) of conditional abstract-record
  cut-ladder and 6-branch terminal-transfer reductions:
    1. General decidable monotonicity theorem for exact integer cut tables
       (`checkMonoUpTo_sound`).
    2. Intermediate certified C_r2 integer ceiling ladder (M* = 177 / 181).
    3. Intermediate certified C_r3 exact integer cut table (C(59)..C(110),
       prefix offsets 87/80/74, hard = 11 - a - rho, M* = 187 / 191).
    4. Parameterized Cut-Ladder, Gate-Interval, and 6-Branch Terminal-Transfer
       Framework parameterized by `(n_cut, coarse_gap, h_shift)`:
         - Stage A instance: n_cut = 99,  coarse_gap = 6, h_shift = 10 -> M* = 177 / 181
         - Stage B instance: n_cut = 100, coarse_gap = 7, h_shift = 11 -> M* = 187 / 191
         - Final instance:   n_cut = 100, coarse_gap = 7, h_shift = 11 -> M* = 192 / 193 / 196.
    5. Conditional abstract-record exclusion theorems:
         - `no_nontrivial_mcycle_le_177_tier1`, `no_nontrivial_mcycle_le_181_tier2`
         - `no_nontrivial_mcycle_le_187_tier1`, `no_nontrivial_mcycle_le_191_tier2`
         - `no_nontrivial_mcycle_le_192_pure`, `no_nontrivial_mcycle_le_193_tier1`,
           and `no_nontrivial_mcycle_le_196_tier2`.
  Scope note: Each exclusion theorem proves `Record -> False` for an abstract
  transfer record encoding the externally certified cut-ladder, clustering, and
  6-branch survivor hypotheses (plus a separate `∀ br, ¬ Survivor br` premise
  for Tier 2). Deriving those records from a concrete Collatz orbit above 2^71
  and external C++20/GMP/Arb certificates is verified externally, not inside
  the Lean kernel.
-/

import CollatzCycle.LatticeExclusion

namespace CollatzCycle

/-! ### 1. General Decidable Monotonicity Helper for Exact Cut Tables -/

/-- Decidable monotonicity check: f 0 <= f 1 <= ... <= f N. -/
def checkMonoUpTo (f : Nat -> Nat) : Nat -> Bool
  | 0 => true
  | n + 1 => decide (f n <= f (n + 1)) && checkMonoUpTo f n

theorem checkMonoUpTo_step {f : Nat -> Nat} {N : Nat}
    (h : checkMonoUpTo f N = true) :
    ∀ k, k < N -> f k <= f (k + 1) := by
  induction N with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [checkMonoUpTo, Bool.and_eq_true] at h
    intro k hk
    by_cases heq : k = n
    · subst heq
      exact of_decide_eq_true h.1
    · exact ih h.2 k (by omega)

theorem checkMonoUpTo_le {f : Nat -> Nat} {N : Nat}
    (h : checkMonoUpTo f N = true) :
    ∀ a b, a <= b -> b <= N -> f a <= f b := by
  have hstep := checkMonoUpTo_step h
  intro a b hab hbN
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ m ih =>
    by_cases heq : a = m + 1
    · subst heq
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (hstep m (by omega))

/--
  If `f` is verified monotone up to `N` via `checkMonoUpTo f N = true` and
  constant (`f n = f N`) for all `n >= N`, then `f` is monotone on all of Nat!
-/
theorem mono_of_checkMonoUpTo {f : Nat -> Nat} {N : Nat}
    (hcheck : checkMonoUpTo f N = true)
    (htail : ∀ n, n >= N -> f n = f N) :
    ∀ a b, a <= b -> f a <= f b := by
  have hle := checkMonoUpTo_le hcheck
  intro a b hab
  by_cases hb : b <= N
  · exact hle a b hab hb
  · have hfb : f b = f N := htail b (by omega)
    rw [hfb]
    by_cases ha : a <= N
    · exact hle a N ha (Nat.le_refl N)
    · rw [htail a (by omega)]
      exact Nat.le_refl _

/-! ### 2. Intermediate Certified C_r2 Integer Ceiling Ladder -/

def C_r2 (n : Nat) : Nat :=
  if n <= 72 then 158438136794017957
  else if n <= 78 then 882652965372534151
  else if n <= 79 then 1190610122029799059
  else if n <= 95 then 65567149082769548107
  else if n <= 99 then 192864940879613758976
  else if n <= 100 then 251271543947221355397
  else if n <= 102 then 428811505221229274698
  else if n <= 107 then 1707014362803009054686
  else 2260386827585738622633

theorem C_r2_mono : ∀ a b, a <= b -> C_r2 a <= C_r2 b :=
  mono_of_checkMonoUpTo (N := 108) (by decide) (by
    intro n hn
    unfold C_r2
    have h1 : ¬ n <= 72 := by omega
    have h2 : ¬ n <= 78 := by omega
    have h3 : ¬ n <= 79 := by omega
    have h4 : ¬ n <= 95 := by omega
    have h5 : ¬ n <= 99 := by omega
    have h6 : ¬ n <= 100 := by omega
    have h7 : ¬ n <= 102 := by omega
    have h8 : ¬ n <= 107 := by omega
    simp [h1, h2, h3, h4, h5, h6, h7, h8])

theorem C_r2_72_lt_KSmallCap  : C_r2 72  < KSmallCap  := by decide
theorem C_r2_78_lt_KSmallCap  : C_r2 78  < KSmallCap  := by decide
theorem C_r2_79_lt_KSmallCap  : C_r2 79  < KSmallCap  := by decide
theorem C_r2_95_lt_W43        : C_r2 95  < W43        := by decide
theorem C_r2_99_lt_Q43        : C_r2 99  < Q43        := by decide
theorem C_r2_100_lt_two_Q43   : C_r2 100 < 2 * Q43    := by decide
theorem C_r2_102_lt_three_Q43 : C_r2 102 < 3 * Q43    := by decide
theorem C_r2_107_lt_KCoarse   : C_r2 107 < KCoarseCap := by decide
theorem C_r2_108_lt_KCoarse   : C_r2 108 < KCoarseCap := by decide

/-! ### 3. Intermediate Certified C_r3 Cut Table -/

/--
  Intermediate integer cut values C(59)..C(110) verified in 768-bit Arb
  (C(n) = 2040000000 + U(25) + U(n)), covering C(72)..C(109) plus C(59), C(60), and C(110).
-/
def C_r3_table_59_to_110 : List Nat := [
  6513689901129356,        -- C(59)
  8496086389217896,        -- C(60)
  10739114201823436,       -- C(61)
  13917376674407167,       -- C(62)
  17522956544495915,       -- C(63)
  22631889714475142,       -- C(64)
  28452055061816535,       -- C(65)
  36698949283872478,       -- C(66)
  46136479275308816,       -- C(67)
  59509005125009684,       -- C(68)
  74927186363022370,       -- C(69)
  96774007231171807,       -- C(70)
  122213363870860464,      -- C(71)
  158259708049123703,      -- C(72)
  201060312648899851,      -- C(73)
  261706709737193888,      -- C(74)
  334551412779784643,      -- C(75)
  437768851594257027,      -- C(76)
  584021311806490215,      -- C(77)
  766189331955249113,      -- C(78)
  962945068751856109,      -- C(79)
  1208846175208341103,     -- C(80)
  1454747281664826097,     -- C(81)
  1761237005895780839,     -- C(82)
  2174954859580475432,     -- C(83)
  2696586578477413605,     -- C(84)
  3400715748541455412,     -- C(85)
  4351092737662837696,     -- C(86)
  5568156372051317205,     -- C(87)
  7191728231357736356,     -- C(88)
  9357884994720091232,     -- C(89)
  12252627022704868612,    -- C(90)
  16133353515620596061,    -- C(91)
  21338424889584716142,    -- C(92)
  28231414140969843992,    -- C(93)
  37334229224751134534,    -- C(94)
  49320966248739951393,    -- C(95)
  65107849456953642301,    -- C(96)
  85937098617250361028,    -- C(97)
  113428772297139428348,   -- C(98)
  149787675741190311365,   -- C(99)
  197899398054149049343,   -- C(100)
  261601187410494170085,   -- C(101)
  346286169220750200690,   -- C(102)
  460509721211110487663,   -- C(103)
  612649347096407787070,   -- C(104)
  816915783920676315352,   -- C(105)
  1089075610256122786956,  -- C(106)
  1452080175476366280542,  -- C(107)
  1949332491580763554216,  -- C(108)
  2598554944492365544203,  -- C(109)
  3487341873206558156662   -- C(110)
]

/-- Intermediate certified cut ceiling ladder C_r3(n), exact for all 59 <= n <= 110. -/
def C_r3 (n : Nat) : Nat :=
  if n <= 59 then 6513689901129356
  else if n <= 110 then C_r3_table_59_to_110.getD (n - 59) 3487341873206558156662
  else 3487341873206558156662

theorem C_r3_mono : ∀ a b, a <= b -> C_r3 a <= C_r3 b :=
  mono_of_checkMonoUpTo (N := 110) (by decide) (by
    intro n hn
    unfold C_r3
    by_cases h110 : n = 110
    · subst h110; rfl
    · have hgt : ¬ n <= 110 := by omega
      have hgt59 : ¬ n <= 59 := by omega
      simp only [hgt59, hgt, ↓reduceIte]
      decide)

-- Exact kernel-checked intermediate cut inequalities (pure `decide`, ZERO `native_decide`):
theorem C_r3_59_lt_KSmallCap  : C_r3 59  < KSmallCap  := by decide
theorem C_r3_60_lt_KSmallCap  : C_r3 60  < KSmallCap  := by decide
theorem C_r3_77_lt_KSmallCap  : C_r3 77  < KSmallCap  := by decide
theorem C_r3_80_lt_KSmallCap  : C_r3 80  < KSmallCap  := by decide
theorem C_r3_93_lt_W43        : C_r3 93  < W43        := by decide
theorem C_r3_96_lt_W43        : C_r3 96  < W43        := by decide
theorem C_r3_100_lt_Q43       : C_r3 100 < Q43        := by decide
theorem C_r3_101_lt_two_Q43   : C_r3 101 < 2 * Q43    := by decide
theorem C_r3_103_lt_three_Q43 : C_r3 103 < 3 * Q43    := by decide
theorem C_r3_104_lt_three_Q43 : C_r3 104 < 3 * Q43    := by decide
theorem C_r3_107_lt_KCoarse   : C_r3 107 < KCoarseCap := by decide
theorem C_r3_110_lt_KCoarse   : C_r3 110 < KCoarseCap := by decide

-- Intermediate middle budget check: 191 / 2^158 < 6 / 2^144 (< 200 / 2^144) in pure Nat:
theorem r3_middle_budget_lt_6_div_144 : 191 < 6 * 2 ^ 14 := by decide
theorem r3_bbm_upper_lt_200M : 193416133 < 200000000 := by decide

/-! ### 4. Exact J = 0 Multiplicity Reduction (a in {1, 2}) -/

theorem lattice_J0_mult_in_one_two {K S : Nat}
    (hK_pos : K > 0) (hJ0 : Q43 * S = P43 * K) (hK_lt : K < 3 * Q43) :
    ∃ a : Nat, (a = 1 ∨ a = 2) ∧ K = a * Q43 := by
  obtain ⟨hdvd, _⟩ := lattice_J0_ge_Q hK_pos hJ0
  obtain ⟨a, ha⟩ := hdvd
  have ha_comm : K = a * Q43 := by rw [ha, Nat.mul_comm]
  have ha_pos : a >= 1 := by
    cases a with
    | zero =>
      simp only [Nat.zero_mul] at ha_comm
      omega
    | succ k => omega
  have ha_lt_3 : a < 3 := by
    by_cases hge : a >= 3
    · have hmul : 3 * Q43 <= a * Q43 := Nat.mul_le_mul_right Q43 hge
      omega
    · omega
  refine ⟨a, by omega, ha_comm⟩

/-! ### 5. Parameterized Cut-Ladder Structure & Shared J = 0 Reduction -/

/--
  Putative nontrivial positive Collatz m-cycle under Barina's 2^71 floor and
  a unified cut upper bound C(n) with small-minimum offset o = p(86) and
  coarse-offset drop `coarse_gap = p(86) - p(144)` (6 in R2, 7 in R3, general in R4+!).
-/
structure CycleWithCutLadderGen (C : Nat -> Nat) (o coarse_gap m : Nat) where
  K : Nat
  S : Nat
  s : Nat
  hK_pos : K > 0
  hK_ge_small : K >= KSmallCap
  -- Coarse cut at least minimum (< 2^144, offset o - coarse_gap): K <= C(m - o + coarse_gap)
  hK_le_coarse : K <= C (m - o + coarse_gap)
  -- Coarse lattice sign: K < KCoarseCap forces exists J >= 0 with Q43*S = P43*K + J
  h_lattice_nonneg : K < KCoarseCap -> ∃ J : Nat, Q43 * S = P43 * K + J
  -- Nonnegative J implies >= 1 small minimum and 795*J <= 100*s when J >= 1
  h_small_from_J : ∀ J : Nat, Q43 * S = P43 * K + J ->
    s >= 1 ∧ (J >= 1 -> 795 * J <= 100 * s)
  -- Single small cut: s >= 1 => K <= C(m - o)
  hK_le_small_cut : s >= 1 -> K <= C (m - o)
  -- Clustering / extreme-pair cut (for m >= 141 and s >= 1):
  h_cluster_or_split : m >= 141 -> s >= 1 ->
    K <= C (m - 23 - o) ∨ (s <= 23 ∧ (s >= 8 -> K <= C (m - 7 - o)))

/-- Backwards-compatible alias for the `coarse_gap = 6` specialization. -/
abbrev CycleWithCutLadder (C : Nat -> Nat) (o m : Nat) :=
  CycleWithCutLadderGen C o 6 m

/--
  Parameterized core elimination of J >= 1 and m <= 140 for any cut ladder C,
  small-minimum offset `o`, and coarse-offset drop `coarse_gap`.
-/
theorem cut_ladder_reduces_to_J0_gen
    (M o coarse_gap : Nat) (C : Nat -> Nat)
    (hC_mono : ∀ a b, a <= b -> C a <= C b)
    (_hM_ge : M >= 141)
    (h_coarse  : C (M - o + coarse_gap) < KCoarseCap)
    (h_long    : C (140 - o + coarse_gap) < KSmallCap)
    (h_cluster : C (M - 23 - o) < KSmallCap)
    (h_residue : C (M - 7 - o) < W43)
    (m : Nat) (_hm_pos : 1 <= m) (hm_le : m <= M)
    (cyc : CycleWithCutLadderGen C o coarse_gap m) :
    m >= 141 ∧ cyc.s >= 1 ∧ Q43 * cyc.S = P43 * cyc.K ∧ cyc.K <= C (m - o) := by
  have hm_ge_141 : m >= 141 := by
    by_cases h140 : m <= 140
    · exfalso
      have h1 : cyc.K <= C (m - o + coarse_gap) := cyc.hK_le_coarse
      have h2 : C (m - o + coarse_gap) <= C (140 - o + coarse_gap) := hC_mono _ _ (by omega)
      have h3 := cyc.hK_ge_small
      omega
    · omega
  have hK_lt_coarse : cyc.K < KCoarseCap := by
    have h1 : cyc.K <= C (m - o + coarse_gap) := cyc.hK_le_coarse
    have h2 : C (m - o + coarse_gap) <= C (M - o + coarse_gap) := hC_mono _ _ (by omega)
    omega
  obtain ⟨J, hJ_eq⟩ := cyc.h_lattice_nonneg hK_lt_coarse
  obtain ⟨hs_pos, hJ_ineq⟩ := cyc.h_small_from_J J hJ_eq
  have hJ0 : J = 0 := by
    by_cases h0 : J = 0
    · exact h0
    · exfalso
      have hJ_pos : J >= 1 := by omega
      have hclust := cyc.h_cluster_or_split hm_ge_141 hs_pos
      cases hclust with
      | inl hfar =>
        have hmono : C (m - 23 - o) <= C (M - 23 - o) := hC_mono _ _ (by omega)
        have hK_ge := cyc.hK_ge_small
        omega
      | inr hnear =>
        obtain ⟨hs_le_23, hextreme⟩ := hnear
        have h795 := hJ_ineq hJ_pos
        have hJ_le_2 : J <= 2 := by omega
        have hs_ge_8 : cyc.s >= 8 := by omega
        have hK_ge_W : cyc.K >= W43 := lattice_J12_ge_W hJ_pos hJ_le_2 hJ_eq
        have hK_le_ext := hextreme hs_ge_8
        have hmono : C (m - 7 - o) <= C (M - 7 - o) := hC_mono _ _ (by omega)
        omega
  subst hJ0
  have hJ0_eq : Q43 * cyc.S = P43 * cyc.K := by omega
  exact ⟨hm_ge_141, hs_pos, hJ0_eq, cyc.hK_le_small_cut hs_pos⟩

/-- Specialization for `coarse_gap = 6`. -/
theorem cut_ladder_reduces_to_J0
    (M o : Nat) (C : Nat -> Nat)
    (hC_mono : ∀ a b, a <= b -> C a <= C b)
    (hM_ge : M >= 141)
    (h_coarse  : C (M - o + 6) < KCoarseCap)
    (h_long    : C (140 - o + 6) < KSmallCap)
    (h_cluster : C (M - 23 - o) < KSmallCap)
    (h_residue : C (M - 7 - o) < W43)
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= M)
    (cyc : CycleWithCutLadder C o m) :
    m >= 141 ∧ cyc.s >= 1 ∧ Q43 * cyc.S = P43 * cyc.K ∧ cyc.K <= C (m - o) :=
  cut_ladder_reduces_to_J0_gen M o 6 C hC_mono hM_ge h_coarse h_long h_cluster h_residue m hm_pos hm_le cyc

/--
  GENERAL TIER 1 SELF-CONTAINED EXCLUSION THEOREM:
  For ANY cut ladder C, small offset `o`, coarse drop `coarse_gap`, and base cut
  index `n_cut` with `C n_cut < Q43`, excludes ALL nontrivial m-cycles for
  `1 <= m <= o + n_cut`!
-/
theorem no_nontrivial_mcycle_tier1_gen
    (o coarse_gap n_cut : Nat) (C : Nat -> Nat)
    (hC_mono : ∀ a b, a <= b -> C a <= C b)
    (hM_ge : o + n_cut >= 141)
    (h_coarse  : C (n_cut + coarse_gap) < KCoarseCap)
    (h_long    : C (140 - o + coarse_gap) < KSmallCap)
    (h_cluster : C (n_cut - 23) < KSmallCap)
    (h_residue : C (n_cut - 7) < W43)
    (h_pure    : C n_cut < Q43)
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= o + n_cut) :
    CycleWithCutLadderGen C o coarse_gap m -> False := by
  intro cyc
  have h1 : o + n_cut - o + coarse_gap = n_cut + coarse_gap := by omega
  have h2 : o + n_cut - 23 - o = n_cut - 23 := by omega
  have h3 : o + n_cut - 7 - o = n_cut - 7 := by omega
  have hred := cut_ladder_reduces_to_J0_gen (o + n_cut) o coarse_gap C hC_mono hM_ge
    (by rw [h1]; exact h_coarse) h_long (by rw [h2]; exact h_cluster) (by rw [h3]; exact h_residue)
    m hm_pos hm_le cyc
  obtain ⟨_, _, hJ0_eq, hK_le⟩ := hred
  have hK_ge_Q := (lattice_J0_ge_Q cyc.hK_pos hJ0_eq).2
  have hmono : C (m - o) <= C n_cut := hC_mono (m - o) n_cut (by omega)
  omega

/-- CONDITIONAL TIER 1 ABSTRACT-RECORD REDUCTION (M* = 177, o = 78, coarse_gap = 6, n_cut = 99). -/
theorem no_nontrivial_mcycle_le_177_tier1
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 177) :
    CycleWithCutLadder C_r2 78 m -> False :=
  no_nontrivial_mcycle_tier1_gen 78 6 99 C_r2 C_r2_mono
    (by decide) (by decide) (by decide) (by decide) (by decide) C_r2_99_lt_Q43
    m hm_pos hm_le

/--
  CONDITIONAL TIER 1 ABSTRACT-RECORD REDUCTION (M* = 187, o = 87, coarse_gap = 7, n_cut = 100):
  Uses the kernel-checked C_r3 integer cut table (prefix offsets 87/80/74) to exclude any
  abstract `CycleWithCutLadderGen C_r3 87 7 m` record for 1 <= m <= 187.
-/
theorem no_nontrivial_mcycle_le_187_tier1
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 187) :
    CycleWithCutLadderGen C_r3 87 7 m -> False :=
  no_nontrivial_mcycle_tier1_gen 87 7 100 C_r3 C_r3_mono
    (by decide) C_r3_107_lt_KCoarse C_r3_60_lt_KSmallCap C_r3_77_lt_KSmallCap
    C_r3_93_lt_W43 C_r3_100_lt_Q43
    m hm_pos hm_le

/-! ### 6. Parameterized Gate-Interval & Terminal-Transfer Theorems (General `n_cut`, `h_shift`) -/

/--
  Uniform cut bound for a in {1, 2} parameterized by `n_cut` (99 in R2, 100 in R3, general in R4+):
    C(n_cut) < Q43 and C(n_cut + 1) < 2*Q43  ==>  C(n_cut - 1 + a) < a * Q43.
-/
theorem terminal_cut_lt_aQ_gen {C : Nat -> Nat} {n_cut a : Nat}
    (hn_pos : n_cut >= 1)
    (ha : a = 1 ∨ a = 2)
    (hC1 : C n_cut < Q43) (hC2 : C (n_cut + 1) < 2 * Q43) :
    C (n_cut - 1 + a) < a * Q43 := by
  cases ha with
  | inl h1 =>
    subst h1
    have heq : n_cut - 1 + 1 = n_cut := by omega
    rw [heq, Nat.one_mul]
    exact hC1
  | inr h2 =>
    subst h2
    have heq : n_cut - 1 + 2 = n_cut + 1 := by omega
    rw [heq]
    exact hC2

/--
  Parameterized Terminal Cut Lower Bound:
  If K = a * Q43 (a in {1, 2}), C is monotone with C(n_cut) < Q43 and C(n_cut + 1) < 2*Q43,
  and a two-cut gives K <= C(max_cut), then max_cut >= n_cut + a!
-/
theorem terminal_max_cut_ge_gen {C : Nat -> Nat} {n_cut K a max_cut : Nat}
    (hn_pos : n_cut >= 1)
    (hC_mono : ∀ x y, x <= y -> C x <= C y)
    (ha : a = 1 ∨ a = 2)
    (hK : K = a * Q43)
    (hC1 : C n_cut < Q43) (hC2 : C (n_cut + 1) < 2 * Q43)
    (hcut : K <= C max_cut) :
    max_cut >= n_cut + a := by
  have hlt := terminal_cut_lt_aQ_gen hn_pos ha hC1 hC2
  by_cases hle : max_cut <= n_cut - 1 + a
  · exfalso
    have hm : C max_cut <= C (n_cut - 1 + a) := hC_mono max_cut (n_cut - 1 + a) hle
    omega
  · omega

/--
  Parameterized Length Lower Bound:
  From a single small cut K <= C(m - o), we get m >= o + n_cut + a!
-/
theorem terminal_m_ge_gen {C : Nat -> Nat} {n_cut K a m o : Nat}
    (hn_pos : n_cut >= 1)
    (hC_mono : ∀ x y, x <= y -> C x <= C y)
    (ha : a = 1 ∨ a = 2)
    (hK : K = a * Q43)
    (hC1 : C n_cut < Q43) (hC2 : C (n_cut + 1) < 2 * Q43)
    (hcut : K <= C (m - o)) :
    m >= o + n_cut + a := by
  have hge := terminal_max_cut_ge_gen hn_pos hC_mono ha hK hC1 hC2 hcut
  omega

/--
  PARAMETERIZED TERMINAL GATE-INTERVAL THEOREM (General `n_cut`):
  Let M = o + n_cut + 3 and m <= M. Suppose K = a * Q43 (a in {1, 2}), C is monotone
  with C(n_cut) < Q43 and C(n_cut + 1) < 2*Q43, and a gate threshold B has offset pB <= o.
  For ANY index t in the exact interval:
      M - pB - (n_cut - 1) - a <= t <= m - 4 + a
  BOTH arc cut values satisfy:
      t - o <= n_cut - 1 + a    AND    (m - t) - pB <= n_cut - 1 + a,
  so a second cut below 2^B at position t is IMPOSSIBLE!
-/
theorem terminal_gate_interval_impossibility_gen
    {C : Nat -> Nat} {n_cut K a m o M pB t : Nat}
    (hn_pos : n_cut >= 1)
    (hC_mono : ∀ x y, x <= y -> C x <= C y)
    (hM_eq : M = o + n_cut + 3)
    (hm_le : m <= M)
    (ha : a = 1 ∨ a = 2)
    (hK : K = a * Q43)
    (hC1 : C n_cut < Q43) (hC2 : C (n_cut + 1) < 2 * Q43)
    (ht_lo : M - pB - (n_cut - 1) - a <= t)
    (ht_hi : t <= m - 4 + a)
    (hcut_t : K <= C (max (t - o) ((m - t) - pB))) :
    False := by
  have hge := terminal_max_cut_ge_gen hn_pos hC_mono ha hK hC1 hC2 hcut_t
  have h1 : t - o <= n_cut - 1 + a := by omega
  have h2 : (m - t) - pB <= n_cut - 1 + a := by omega
  have hmax : max (t - o) ((m - t) - pB) <= n_cut - 1 + a := Nat.max_le.mpr ⟨h1, h2⟩
  omega

/--
  Parameterized Small-Minimum Lower Endpoint (B = 86, pB = o):
  For ANY `n_cut >= 1` and `M = o + n_cut + 3`, the lower endpoint simplifies
  invariantly to `4 - a`, forcing small-minimum span `rho <= 3 - a`!
-/
theorem terminal_small_lower_endpoint_gen {o M n_cut a : Nat}
    (hn_pos : n_cut >= 1) (hM_eq : M = o + n_cut + 3) (_ha : a = 1 ∨ a = 2) :
    M - o - (n_cut - 1) - a = 4 - a := by
  omega

/--
  PARAMETERIZED GATE SCHEDULE ENDPOINTS BY `h_shift = 4 + coarse_gap`:
  For ANY `coarse_gap >= 4`, `h_shift := 4 + coarse_gap` (10 for R2, 11 for R3,
  general for R4+!), `o >= coarse_gap + 6`, `n_cut >= 1`, `M = o + n_cut + 3`:
    - B = 144/158 (pB = o - coarse_gap):         lower endpoint from -rho is hard := h_shift - a - rho,
    - B = 96      (pB = o - coarse_gap + 3):     lower endpoint from -rho is hard - 3,
    - B = 92      (pB = o - coarse_gap + 4):     lower endpoint from -rho is hard - 4,
    - hard lies in [h_shift - 3, h_shift - 1]!
-/
theorem terminal_gate_schedule_endpoints_gen
    {o M n_cut coarse_gap h_shift a rho : Nat}
    (hn_pos : n_cut >= 1)
    (hcg : coarse_gap >= 4)
    (hshift : h_shift = 4 + coarse_gap)
    (ho : o >= coarse_gap + 6)
    (hM_eq : M = o + n_cut + 3)
    (ha : a = 1 ∨ a = 2) (hrho : rho <= 3 - a) :
    let hard := h_shift - a - rho
    M - (o - coarse_gap) - (n_cut - 1) - a - rho = hard ∧
    M - (o - coarse_gap + 3) - (n_cut - 1) - a - rho = hard - 3 ∧
    M - (o - coarse_gap + 4) - (n_cut - 1) - a - rho = hard - 4 ∧
    hard >= h_shift - 3 ∧ hard <= h_shift - 1 := by
  dsimp only
  omega

-- Specializations for `n_cut = 99, coarse_gap = 6, h_shift = 10`:
theorem terminal_max_cut_ge {C : Nat -> Nat} {K a max_cut : Nat}
    (hC_mono : ∀ x y, x <= y -> C x <= C y)
    (ha : a = 1 ∨ a = 2) (hK : K = a * Q43)
    (hC99 : C 99 < Q43) (hC100 : C 100 < 2 * Q43)
    (hcut : K <= C max_cut) : max_cut >= 99 + a :=
  terminal_max_cut_ge_gen (n_cut := 99) (by decide) hC_mono ha hK hC99 hC100 hcut

theorem terminal_m_ge_o_plus_99_plus_a {C : Nat -> Nat} {K a m o : Nat}
    (hC_mono : ∀ x y, x <= y -> C x <= C y)
    (ha : a = 1 ∨ a = 2) (hK : K = a * Q43)
    (hC99 : C 99 < Q43) (hC100 : C 100 < 2 * Q43)
    (hcut : K <= C (m - o)) : m >= o + 99 + a :=
  terminal_m_ge_gen (n_cut := 99) (by decide) hC_mono ha hK hC99 hC100 hcut

theorem terminal_gate_interval_impossibility
    {C : Nat -> Nat} {K a m o M pB t : Nat}
    (hC_mono : ∀ x y, x <= y -> C x <= C y)
    (hM_eq : M = o + 102) (hm_le : m <= M)
    (ha : a = 1 ∨ a = 2) (hK : K = a * Q43)
    (hC99 : C 99 < Q43) (hC100 : C 100 < 2 * Q43)
    (ht_lo : M - pB - 98 - a <= t) (ht_hi : t <= m - 4 + a)
    (hcut_t : K <= C (max (t - o) ((m - t) - pB))) : False :=
  terminal_gate_interval_impossibility_gen (n_cut := 99) (by decide) hC_mono
    hM_eq hm_le ha hK hC99 hC100 ht_lo ht_hi hcut_t

theorem terminal_gate_schedule_endpoints {o M a rho : Nat}
    (ho : o >= 12) (hM_eq : M = o + 102)
    (ha : a = 1 ∨ a = 2) (hrho : rho <= 3 - a) :
    let hard := 10 - a - rho
    M - (o - 6) - 98 - a - rho = hard ∧
    M - (o - 3) - 98 - a - rho = hard - 3 ∧
    M - (o - 2) - 98 - a - rho = hard - 4 ∧
    hard >= 7 ∧ hard <= 9 := by
  have h := terminal_gate_schedule_endpoints_gen (o := o) (M := M) (n_cut := 99)
    (coarse_gap := 6) (h_shift := 10) (a := a) (rho := rho)
    (by decide) (by decide) rfl (by omega) hM_eq ha hrho
  dsimp only at h ⊢
  have h1 : o - 6 + 3 = o - 3 := by omega
  have h2 : o - 6 + 4 = o - 2 := by omega
  rw [h1, h2] at h
  exact h

-- Specialization for `n_cut = 100, coarse_gap = 7, h_shift = 11 -> hard = 11 - a - rho`:
theorem terminal_gate_schedule_endpoints_r3 {o M a rho : Nat}
    (ho : o >= 13) (hM_eq : M = o + 103)
    (ha : a = 1 ∨ a = 2) (hrho : rho <= 3 - a) :
    let hard := 11 - a - rho
    M - (o - 7) - 99 - a - rho = hard ∧
    M - (o - 4) - 99 - a - rho = hard - 3 ∧
    M - (o - 3) - 99 - a - rho = hard - 4 ∧
    hard >= 8 ∧ hard <= 10 := by
  have h := terminal_gate_schedule_endpoints_gen (o := o) (M := M) (n_cut := 100)
    (coarse_gap := 7) (h_shift := 11) (a := a) (rho := rho)
    (by decide) (by decide) rfl (by omega) hM_eq ha hrho
  dsimp only at h ⊢
  have h1 : o - 7 + 3 = o - 4 := by omega
  have h2 : o - 7 + 4 = o - 3 := by omega
  rw [h1, h2] at h
  exact h

/-! ### 7. Parameterized 6-Branch (a, rho, e) Exhaustive Partition (`h_shift`) -/

/-- The exact 6 terminal branches shared by `h_shift = 10`, `h_shift = 11`,
    and general `h_shift` (following Gu 2026 and Reichelt 2026). -/
inductive TerminalBranch where
  | b100  -- a=1, rho=0, e=0, hard=h_shift-1, tail=2
  | b111  -- a=1, rho=1, e=1, hard=h_shift-2, tail=1 (x_{-2} >= 2^92 split)
  | b112  -- a=1, rho=1, e=2, hard=h_shift-2, tail=0 (x_{-2} <  2^92 split)
  | b122  -- a=1, rho=2, e=2, hard=h_shift-3, tail=0
  | b200  -- a=2, rho=0, e=0, hard=h_shift-2, tail=1
  | b211  -- a=2, rho=1, e=1, hard=h_shift-3, tail=0
  deriving DecidableEq, Repr

def branchA : TerminalBranch -> Nat
  | .b100 => 1 | .b111 => 1 | .b112 => 1 | .b122 => 1 | .b200 => 2 | .b211 => 2

def branchRho : TerminalBranch -> Nat
  | .b100 => 0 | .b111 => 1 | .b112 => 1 | .b122 => 2 | .b200 => 0 | .b211 => 1

def branchE : TerminalBranch -> Nat
  | .b100 => 0 | .b111 => 1 | .b112 => 2 | .b122 => 2 | .b200 => 0 | .b211 => 1

/-- Parameterized hard gate index `hard = h_shift - a - rho` (10 for `coarse_gap = 6`, 11 for `coarse_gap = 7`). -/
def branchHardGen (h_shift : Nat) (br : TerminalBranch) : Nat :=
  h_shift - branchA br - branchRho br

def branchHard (br : TerminalBranch) : Nat := branchHardGen 10 br
def branchHardR3 (br : TerminalBranch) : Nat := branchHardGen 11 br
def branchTail (br : TerminalBranch) : Nat := 3 - branchA br - branchE br

def matchesBranch (a rho : Nat) (x_m2_ge_92 : Prop) (br : TerminalBranch) : Prop :=
  branchA br = a ∧ branchRho br = rho ∧
  (br = .b111 -> x_m2_ge_92) ∧
  (br = .b112 -> ¬ x_m2_ge_92)

/--
  PARAMETERIZED 6-BRANCH EXHAUSTIVE PARTITION THEOREM (for ANY `h_shift : Nat`!):
  For ANY `h_shift`, ANY `a in {1, 2}`, ANY `rho <= 3 - a`, and ANY truth value of
  `x_m2_ge_92`, the configuration falls into one of the EXACT 6 terminal branches
  with `branchHardGen h_shift br = h_shift - a - rho` and `branchTail br = 3 - a - e`!
-/
theorem terminal_six_branch_partition_gen
    (h_shift a rho : Nat) (x_m2_ge_92 : Prop)
    (ha : a = 1 ∨ a = 2) (hrho : rho <= 3 - a) :
    ∃ br : TerminalBranch,
      matchesBranch a rho x_m2_ge_92 br ∧
      branchHardGen h_shift br = h_shift - a - rho ∧
      branchTail br = 3 - a - branchE br := by
  cases ha with
  | inl ha1 =>
    subst ha1
    have hcases : rho = 0 ∨ rho = 1 ∨ rho = 2 := by omega
    cases hcases with
    | inl hr0 =>
      subst hr0
      exact ⟨.b100, ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h)⟩, rfl, rfl⟩
    | inr h12 =>
      cases h12 with
      | inl hr1 =>
        subst hr1
        by_cases h92 : x_m2_ge_92
        · exact ⟨.b111, ⟨rfl, rfl, (fun _ => h92), (by intro h; cases h)⟩, rfl, rfl⟩
        · exact ⟨.b112, ⟨rfl, rfl, (by intro h; cases h), (fun _ => h92)⟩, rfl, rfl⟩
      | inr hr2 =>
        subst hr2
        exact ⟨.b122, ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h)⟩, rfl, rfl⟩
  | inr ha2 =>
    subst ha2
    have hcases : rho = 0 ∨ rho = 1 := by omega
    cases hcases with
    | inl hr0 =>
      subst hr0
      exact ⟨.b200, ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h)⟩, rfl, rfl⟩
    | inr hr1 =>
      subst hr1
      exact ⟨.b211, ⟨rfl, rfl, (by intro h; cases h), (by intro h; cases h)⟩, rfl, rfl⟩

theorem terminal_six_branch_partition
    (a rho : Nat) (x_m2_ge_92 : Prop)
    (ha : a = 1 ∨ a = 2) (hrho : rho <= 3 - a) :
    ∃ br : TerminalBranch,
      matchesBranch a rho x_m2_ge_92 br ∧
      branchHard br = 10 - a - rho ∧
      branchTail br = 3 - a - branchE br :=
  terminal_six_branch_partition_gen 10 a rho x_m2_ge_92 ha hrho

theorem terminal_six_branch_exclusion
    (Survivor : TerminalBranch -> Prop)
    (h_no_surv : ∀ br : TerminalBranch, ¬ Survivor br)
    (a rho : Nat) (x_m2_ge_92 : Prop)
    (ha : a = 1 ∨ a = 2) (hrho : rho <= 3 - a)
    (h_transfer : ∀ br : TerminalBranch, matchesBranch a rho x_m2_ge_92 br -> Survivor br) :
    False := by
  obtain ⟨br, hmatch, _, _⟩ := terminal_six_branch_partition_gen 0 a rho x_m2_ge_92 ha hrho
  exact h_no_surv br (h_transfer br hmatch)

/-! ### 8. Parameterized Conditional Tier 2 Terminal-Transfer Reduction (`M* = 181, 191, 196`) -/

/--
  Parameterized Tier 2 cycle structure with cut ladder `C`, small-minimum offset `o`,
  coarse-offset drop `coarse_gap`, base cut index `n_cut`, gate shift `h_shift`,
  and branch survivor predicate `Survivor`.
-/
structure CycleWithTerminalTransferGen
    (C : Nat -> Nat) (o coarse_gap n_cut h_shift m : Nat)
    (Survivor : TerminalBranch -> Prop)
    extends CycleWithCutLadderGen C o coarse_gap m where
  rho : Nat
  x_m2_ge_92 : Prop
  h_span_from_gate : ∀ a : Nat, (a = 1 ∨ a = 2) -> K = a * Q43 ->
    m >= o + n_cut + a -> rho <= 3 - a
  h_branch_survivor : ∀ a : Nat, (a = 1 ∨ a = 2) -> K = a * Q43 ->
    rho <= 3 - a ->
    ∀ br : TerminalBranch,
      matchesBranch a rho x_m2_ge_92 br ->
      branchHardGen h_shift br = h_shift - a - rho ->
      Survivor br

/-- Backwards-compatible Tier 2 abstract transfer record (`coarse_gap = 6, n_cut = 99, h_shift = 10`). -/
structure CycleWithTerminalTransfer (C : Nat -> Nat) (o : Nat) (m : Nat)
    (Survivor : TerminalBranch -> Prop) extends CycleWithCutLadder C o m where
  rho : Nat
  x_m2_ge_92 : Prop
  h_span_from_gate : ∀ a : Nat, (a = 1 ∨ a = 2) -> K = a * Q43 ->
    m >= o + 99 + a -> rho <= 3 - a
  h_branch_survivor : ∀ a : Nat, (a = 1 ∨ a = 2) -> K = a * Q43 ->
    rho <= 3 - a ->
    ∀ br : TerminalBranch, matchesBranch a rho x_m2_ge_92 br -> Survivor br

/--
  PARAMETERIZED CONDITIONAL TIER 2 ABSTRACT-RECORD REDUCTION:
  For any cut ladder `C`, small offset `o`, coarse drop `coarse_gap`, base cut
  index `n_cut >= 1`, and gate shift `h_shift`, given the cut-table inequalities
  and a separate hypothesis `h_no_surv : ∀ br, ¬ Survivor br` that none of the
  6 terminal branches has a survivor, excludes any abstract
  `CycleWithTerminalTransferGen C o coarse_gap n_cut h_shift m Survivor` record
  for `1 <= m <= o + n_cut + 3`.
-/
theorem no_nontrivial_mcycle_tier2_gen
    (o coarse_gap n_cut h_shift : Nat) (C : Nat -> Nat)
    (hC_mono : ∀ a b, a <= b -> C a <= C b)
    (hn_pos : n_cut >= 1)
    (hM_ge : o + n_cut + 3 >= 141)
    (h_coarse  : C (n_cut + 3 + coarse_gap) < KCoarseCap)
    (h_long    : C (140 - o + coarse_gap) < KSmallCap)
    (h_cluster : C (n_cut + 3 - 23) < KSmallCap)
    (h_residue : C (n_cut + 3 - 7) < W43)
    (h_a1      : C n_cut < Q43)
    (h_a2      : C (n_cut + 1) < 2 * Q43)
    (h_a3      : C (n_cut + 3) < 3 * Q43)
    (Survivor : TerminalBranch -> Prop)
    (h_no_surv : ∀ br : TerminalBranch, ¬ Survivor br)
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= o + n_cut + 3) :
    CycleWithTerminalTransferGen C o coarse_gap n_cut h_shift m Survivor -> False := by
  intro cyc
  have h1 : o + n_cut + 3 - o + coarse_gap = n_cut + 3 + coarse_gap := by omega
  have h2 : o + n_cut + 3 - 23 - o = n_cut + 3 - 23 := by omega
  have h3 : o + n_cut + 3 - 7 - o = n_cut + 3 - 7 := by omega
  have hred := cut_ladder_reduces_to_J0_gen (o + n_cut + 3) o coarse_gap C hC_mono hM_ge
    (by rw [h1]; exact h_coarse) h_long (by rw [h2]; exact h_cluster) (by rw [h3]; exact h_residue)
    m hm_pos hm_le cyc.toCycleWithCutLadderGen
  obtain ⟨_, _, hJ0_eq, hK_le⟩ := hred
  have hK_lt_3Q : cyc.K < 3 * Q43 := by
    have hm : C (m - o) <= C (n_cut + 3) := hC_mono (m - o) (n_cut + 3) (by omega)
    omega
  obtain ⟨a, ha, hKa⟩ := lattice_J0_mult_in_one_two cyc.hK_pos hJ0_eq hK_lt_3Q
  have hm_ge := terminal_m_ge_gen hn_pos hC_mono ha hKa h_a1 h_a2 hK_le
  have hrho : cyc.rho <= 3 - a := cyc.h_span_from_gate a ha hKa hm_ge
  obtain ⟨br, hmatch, hhard, _⟩ :=
    terminal_six_branch_partition_gen h_shift a cyc.rho cyc.x_m2_ge_92 ha hrho
  exact h_no_surv br (cyc.h_branch_survivor a ha hKa hrho br hmatch hhard)

/-- CONDITIONAL TIER 2 ABSTRACT-RECORD REDUCTION (M* = 181, o = 79, coarse_gap = 6, n_cut = 99, h_shift = 10). -/
theorem no_nontrivial_mcycle_le_181_tier2
    (Survivor : TerminalBranch -> Prop)
    (h_no_surv : ∀ br : TerminalBranch, ¬ Survivor br)
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 181) :
    CycleWithTerminalTransfer C_r2 79 m Survivor -> False := by
  intro cyc
  exact no_nontrivial_mcycle_tier2_gen 79 6 99 10 C_r2 C_r2_mono
    (by decide) (by decide) C_r2_108_lt_KCoarse C_r2_72_lt_KSmallCap
    C_r2_79_lt_KSmallCap C_r2_95_lt_W43 C_r2_99_lt_Q43 C_r2_100_lt_two_Q43 C_r2_102_lt_three_Q43
    Survivor h_no_surv m hm_pos hm_le
    { toCycleWithCutLadderGen := cyc.toCycleWithCutLadderGen
      rho := cyc.rho
      x_m2_ge_92 := cyc.x_m2_ge_92
      h_span_from_gate := cyc.h_span_from_gate
      h_branch_survivor := fun a ha hKa hrho br hmatch _ =>
        cyc.h_branch_survivor a ha hKa hrho br hmatch }

/--
  CONDITIONAL TIER 2 ABSTRACT-RECORD REDUCTION (M* = 191, o = 88, coarse_gap = 7,
  n_cut = 100, h_shift = 11 -> hard = 11 - a - rho):
  Given the kernel-checked C_r3 integer cut table and a separate `h_no_surv` hypothesis
  that all 6 terminal branches have 0 survivors, excludes any abstract
  `CycleWithTerminalTransferGen C_r3 88 7 100 11 m Survivor` record for 1 <= m <= 191.
-/
theorem no_nontrivial_mcycle_le_191_tier2
    (Survivor : TerminalBranch -> Prop)
    (h_no_surv : ∀ br : TerminalBranch, ¬ Survivor br)
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 191) :
    CycleWithTerminalTransferGen C_r3 88 7 100 11 m Survivor -> False :=
  no_nontrivial_mcycle_tier2_gen 88 7 100 11 C_r3 C_r3_mono
    (by decide) (by decide) C_r3_110_lt_KCoarse C_r3_59_lt_KSmallCap
    C_r3_80_lt_KSmallCap C_r3_96_lt_W43 C_r3_100_lt_Q43 C_r3_101_lt_two_Q43 C_r3_103_lt_three_Q43
    Survivor h_no_surv m hm_pos hm_le

/-! ### 9. Final Certified Cut Tables (`C_r4_pure` & `C_r4_elem`) and Conditional Reductions for M* = 192 / 193 / 196 -/

/--
  Exact integer cut table C_r4_pure(54)..C_r4_pure(110) ingested verbatim from
  `certificates/certified_summary_m196.json` (`tier1_pure.C`, arc_charge = 1,020,000,000,
  prefix offsets 92/85/78, pure prefix + crossing bounds without incoming-run lemma).
-/
def C_r4_pure_table_54_to_110 : List Nat := [
  1677098246929481,        -- C(54)
  2224721867466095,        -- C(55)
  3000678185292653,        -- C(56)
  3875314831442772,        -- C(57)
  5114632870204105,        -- C(58)
  6513689901129356,        -- C(59)
  8496086389217896,        -- C(60)
  10739114201823436,       -- C(61)
  13917376674407167,       -- C(62)
  17522956544495915,       -- C(63)
  22631889714475142,       -- C(64)
  28452055061816535,       -- C(65)
  36698949283872478,       -- C(66)
  46136479275308816,       -- C(67)
  59509005125009684,       -- C(68)
  74927186363022370,       -- C(69)
  96774007231171807,       -- C(70)
  122213363870860464,      -- C(71)
  158259708049123703,      -- C(72)
  201060312648899851,      -- C(73)
  261706709737193888,      -- C(74)
  334551412779784643,      -- C(75)
  437768851594257027,      -- C(76)
  584021311806490215,      -- C(77)
  766189331955249113,      -- C(78)
  962945068751856109,      -- C(79)
  1208846175208341103,     -- C(80)
  1454747281664826097,     -- C(81)
  1761237005895780839,     -- C(82)
  2174954859580475432,     -- C(83)
  2696586578477413605,     -- C(84)
  3400715748541455412,     -- C(85)
  4351092737662837696,     -- C(86)
  5568156372051317205,     -- C(87)
  7191728231357736356,     -- C(88)
  9357884994720091232,     -- C(89)
  12252627022704868612,    -- C(90)
  16133353515620596061,    -- C(91)
  21338424889584716142,    -- C(92)
  28231414140969843992,    -- C(93)
  37334229224751134534,    -- C(94)
  49320966248739951393,    -- C(95)
  65107849456953642301,    -- C(96)
  85937098617250361028,    -- C(97)
  113428772297139428348,   -- C(98)
  149787675741190311365,   -- C(99)
  197899398054149049343,   -- C(100)
  261601187410494170085,   -- C(101)
  346286169220750200690,   -- C(102)
  460509721211110487663,   -- C(103)
  612649347096407787070,   -- C(104)
  816915783920676315352,   -- C(105)
  1089075610256122786956,  -- C(106)
  1452080175476366280542,  -- C(107)
  1949332491580763554216,  -- C(108)
  2598554944492365544203,  -- C(109)
  3487341873206558156662   -- C(110)
]

/-- Final pure-prefix cut ceiling ladder C_r4_pure(n), exact for 54 <= n <= 110. -/
def C_r4_pure (n : Nat) : Nat :=
  if n <= 54 then 1677098246929481
  else if n <= 110 then C_r4_pure_table_54_to_110.getD (n - 54) 3487341873206558156662
  else 3487341873206558156662

theorem C_r4_pure_mono : ∀ a b, a <= b -> C_r4_pure a <= C_r4_pure b :=
  mono_of_checkMonoUpTo (N := 110) (by decide) (by
    intro n hn
    unfold C_r4_pure
    by_cases h110 : n = 110
    · subst h110; rfl
    · have hgt : ¬ n <= 110 := by omega
      have hgt54 : ¬ n <= 54 := by omega
      simp only [hgt54, hgt, ↓reduceIte]
      decide)

theorem C_r4_pure_55_lt_KSmallCap : C_r4_pure 55  < KSmallCap  := by decide
theorem C_r4_pure_77_lt_KSmallCap : C_r4_pure 77  < KSmallCap  := by decide
theorem C_r4_pure_93_lt_W43       : C_r4_pure 93  < W43        := by decide
theorem C_r4_pure_100_lt_Q43      : C_r4_pure 100 < Q43        := by decide
theorem C_r4_pure_107_lt_KCoarse  : C_r4_pure 107 < KCoarseCap := by decide

/--
  Exact elementary-incoming integer cut table C_r4_elem(54)..C_r4_elem(110)
  ingested verbatim from `certificates/certified_summary_m196.json` (`tier1.C` / `tier2_local.C`,
  arc_charge = 2,000,100,000,000 from `paper/INCOMING.md`, prefix offsets 93/86/79).
-/
def C_r4_elem_table_54_to_110 : List Nat := [
  1681096406929481,        -- C(54)
  2228720027466095,        -- C(55)
  3004676345292653,        -- C(56)
  3879312991442772,        -- C(57)
  5118631030204105,        -- C(58)
  6517688061129356,        -- C(59)
  8500084549217896,        -- C(60)
  10743112361823436,       -- C(61)
  13921374834407167,       -- C(62)
  17526954704495915,       -- C(63)
  22635887874475142,       -- C(64)
  28456053221816535,       -- C(65)
  36702947443872478,       -- C(66)
  46140477435308816,       -- C(67)
  59513003285009684,       -- C(68)
  74931184523022370,       -- C(69)
  96778005391171807,       -- C(70)
  122217362030860464,      -- C(71)
  158263706209123703,      -- C(72)
  201064310808899851,      -- C(73)
  261710707897193888,      -- C(74)
  334555410939784643,      -- C(75)
  437772849754257027,      -- C(76)
  584025309966490215,      -- C(77)
  766193330115249113,      -- C(78)
  962949066911856109,      -- C(79)
  1208850173368341103,     -- C(80)
  1454751279824826097,     -- C(81)
  1761241004055780839,     -- C(82)
  2174958857740475432,     -- C(83)
  2696590576637413605,     -- C(84)
  3400719746701455412,     -- C(85)
  4351096735822837696,     -- C(86)
  5568160370211317205,     -- C(87)
  7191732229517736356,     -- C(88)
  9357888992880091232,     -- C(89)
  12252631020864868612,    -- C(90)
  16133357513780596061,    -- C(91)
  21338428887744716142,    -- C(92)
  28231418139129843992,    -- C(93)
  37334233222911134534,    -- C(94)
  49320970246899951393,    -- C(95)
  65107853455113642301,    -- C(96)
  85937102615410361028,    -- C(97)
  113428776295299428348,   -- C(98)
  149787679739350311365,   -- C(99)
  197899402052309049343,   -- C(100)
  261601191408654170085,   -- C(101)
  346286173218910200690,   -- C(102)
  460509725209270487663,   -- C(103)
  612649351094567787070,   -- C(104)
  816915787918836315352,   -- C(105)
  1089075614254282786956,  -- C(106)
  1452080179474526280542,  -- C(107)
  1949332495578923554216,  -- C(108)
  2598554948490525544203,  -- C(109)
  3487341877204718156662   -- C(110)
]

/-- Final elementary-incoming cut ceiling ladder C_r4_elem(n), exact for 54 <= n <= 110. -/
def C_r4_elem (n : Nat) : Nat :=
  if n <= 54 then 1681096406929481
  else if n <= 110 then C_r4_elem_table_54_to_110.getD (n - 54) 3487341877204718156662
  else 3487341877204718156662

theorem C_r4_elem_mono : ∀ a b, a <= b -> C_r4_elem a <= C_r4_elem b :=
  mono_of_checkMonoUpTo (N := 110) (by decide) (by
    intro n hn
    unfold C_r4_elem
    by_cases h110 : n = 110
    · subst h110; rfl
    · have hgt : ¬ n <= 110 := by omega
      have hgt54 : ¬ n <= 54 := by omega
      simp only [hgt54, hgt, ↓reduceIte]
      decide)

theorem C_r4_elem_54_lt_KSmallCap  : C_r4_elem 54  < KSmallCap  := by decide
theorem C_r4_elem_77_lt_KSmallCap  : C_r4_elem 77  < KSmallCap  := by decide
theorem C_r4_elem_80_lt_KSmallCap  : C_r4_elem 80  < KSmallCap  := by decide
theorem C_r4_elem_93_lt_W43        : C_r4_elem 93  < W43        := by decide
theorem C_r4_elem_96_lt_W43        : C_r4_elem 96  < W43        := by decide
theorem C_r4_elem_100_lt_Q43       : C_r4_elem 100 < Q43        := by decide
theorem C_r4_elem_101_lt_two_Q43   : C_r4_elem 101 < 2 * Q43    := by decide
theorem C_r4_elem_103_lt_three_Q43 : C_r4_elem 103 < 3 * Q43    := by decide
theorem C_r4_elem_107_lt_KCoarse   : C_r4_elem 107 < KCoarseCap := by decide
theorem C_r4_elem_110_lt_KCoarse   : C_r4_elem 110 < KCoarseCap := by decide

-- Middle budget check: 196 / 2^158 < 6 / 2^144 (< 200 / 2^144) in pure Nat:
theorem r4_middle_budget_lt_6_div_144 : 196 < 6 * 2 ^ 14 := by decide

-- Gate-schedule invariance check (o = 93, M = 196, n_cut = 100, coarse_gap = 7, h_shift = 11):
theorem terminal_gate_schedule_endpoints_r4 {a rho : Nat}
    (ha : a = 1 ∨ a = 2) (hrho : rho <= 3 - a) :
    let hard := 11 - a - rho
    196 - (93 - 7) - 99 - a - rho = hard ∧
    196 - (93 - 4) - 99 - a - rho = hard - 3 ∧
    196 - (93 - 3) - 99 - a - rho = hard - 4 ∧
    hard >= 8 ∧ hard <= 10 :=
  terminal_gate_schedule_endpoints_r3 (o := 93) (M := 196) (by decide) (by decide) ha hrho

/--
  CONDITIONAL PURE-PREFIX ABSTRACT-RECORD REDUCTION (M* = 192, o = 92, coarse_gap = 7, n_cut = 100):
  Uses the kernel-checked `C_r4_pure` cut table (prefix offsets 92/85/78, pure kernel `decide`).
  Excludes any abstract `CycleWithCutLadderGen C_r4_pure 92 7 m` record for 1 <= m <= 192.
  Deriving the transfer record from a concrete Collatz orbit above 2^71 and external
  prefix/crossing certificates is verified externally.
-/
theorem no_nontrivial_mcycle_le_192_pure
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 192) :
    CycleWithCutLadderGen C_r4_pure 92 7 m -> False :=
  no_nontrivial_mcycle_tier1_gen 92 7 100 C_r4_pure C_r4_pure_mono
    (by decide) C_r4_pure_107_lt_KCoarse C_r4_pure_55_lt_KSmallCap C_r4_pure_77_lt_KSmallCap
    C_r4_pure_93_lt_W43 C_r4_pure_100_lt_Q43
    m hm_pos hm_le

/--
  CONDITIONAL TIER 1 ABSTRACT-RECORD REDUCTION (M* = 193, o = 93, coarse_gap = 7, n_cut = 100):
  Uses the kernel-checked `C_r4_elem` cut table (arc_charge = 2,000,100,000,000 from the
  elementary incoming-run determinant lemma in `paper/INCOMING.md`, prefix offsets 93/86/79).
  Excludes any abstract `CycleWithCutLadderGen C_r4_elem 93 7 m` record for 1 <= m <= 193.
  Deriving the transfer record from a concrete Collatz orbit above 2^71 and external
  analytic/computational certificates is verified externally.
-/
theorem no_nontrivial_mcycle_le_193_tier1
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 193) :
    CycleWithCutLadderGen C_r4_elem 93 7 m -> False :=
  no_nontrivial_mcycle_tier1_gen 93 7 100 C_r4_elem C_r4_elem_mono
    (by decide) C_r4_elem_107_lt_KCoarse C_r4_elem_54_lt_KSmallCap C_r4_elem_77_lt_KSmallCap
    C_r4_elem_93_lt_W43 C_r4_elem_100_lt_Q43
    m hm_pos hm_le

/--
  CONDITIONAL TIER 2 ABSTRACT-RECORD REDUCTION
  (M* = 196, o = 93, coarse_gap = 7, n_cut = 100, h_shift = 11 -> hard = 11 - a - rho):
  Given the kernel-checked `C_r4_elem` cut table (C(54), C(80), C(96), C(100), C(101),
  C(103), C(110)) and an explicit external survivor-free hypothesis
  `h_no_surv : ∀ br : TerminalBranch, ¬ Survivor br` across all 6 terminal branches,
  excludes any abstract `CycleWithTerminalTransferGen C_r4_elem 93 7 100 11 m Survivor`
  record for 1 <= m <= 196.
  Scope note: This theorem formally proves the conditional reduction from the abstract
  transfer record and survivor-free premise; deriving the transfer record from a concrete
  Collatz orbit above 2^71, the 768-bit Arb analytic/crossing bounds, the C++20/GMP
  prefix/high-window ladders, and the 6 terminal branch searches is verified externally.
-/
theorem no_nontrivial_mcycle_le_196_tier2
    (Survivor : TerminalBranch -> Prop)
    (h_no_surv : ∀ br : TerminalBranch, ¬ Survivor br)
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 196) :
    CycleWithTerminalTransferGen C_r4_elem 93 7 100 11 m Survivor -> False :=
  no_nontrivial_mcycle_tier2_gen 93 7 100 11 C_r4_elem C_r4_elem_mono
    (by decide) (by decide) C_r4_elem_110_lt_KCoarse C_r4_elem_54_lt_KSmallCap
    C_r4_elem_80_lt_KSmallCap C_r4_elem_96_lt_W43 C_r4_elem_100_lt_Q43
    C_r4_elem_101_lt_two_Q43 C_r4_elem_103_lt_three_Q43
    Survivor h_no_surv m hm_pos hm_le

end CollatzCycle
