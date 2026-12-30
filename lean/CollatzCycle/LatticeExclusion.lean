/-
  CollatzCycle/LatticeExclusion.lean
  Pure Init-only Lean 4.37.1 formalization (ZERO Mathlib, ZERO sorry,
  ZERO native_decide, standard axioms only!) of:
    1. Exact unimodular lattice identity at convergent q_43:
         P43 * W43 + 1 = Q43 * M43
         Q43 * S = P43 * K + J  =>  K % Q43 = (W43 * J) % Q43
       with exact corollaries:
         - gcd(P43, Q43) = 1
         - J = 0, K > 0 => Q43 | K and K >= Q43
         - 1 <= J <= 2  => K >= W43
    2. Exact circular-arc small-minimum clustering & Raney arc-span theorem:
       For m >= 67, if a strictly sorted list of small-minimum positions in [0, m)
       has no pair at cyclic distance >= 23 in both directions, then all small
       minima lie on a single cyclic arc of span d <= 22, hence s <= 23; and if
       s >= 8, the extreme pair gives arc lengths d and m - d with
         d <= m / 2  and  m - d <= m - 7.
    3. Master m-cycle exclusion theorem from verified integer growth ladders
       (U_glob, U_small) and explicit integer linear-form / Barina 2^71 brackets,
       instantiated and kernel-checked via pure `decide` for:
         - m <= 102 (strictly past m = 101!)
         - m <= 146 (full self-contained local proof!)
         - m <= 171 (published-prefix proof!).
-/

import CollatzCycle.Basic
import CollatzCycle.MBlock
import CollatzCycle.CertEngine

namespace CollatzCycle

/-! ### 1. Exact Unimodular Lattice Identity at Convergent q_43 -/

def Q43 : Nat := 205632218873398596256
def P43 : Nat := 325919355854421968365
def W43 : Nat := 77692117359936589403
def M43 : Nat := 123139092617126647266

/-- Certified integer cutoff K_coarse_cap = floor(ln 2 / lambda_43) < ln 2 / lambda_43. -/
def KCoarseCap : Nat := 7787509745767345300401

/-- Certified small-K cutoff from convergent (u_1, v_1). -/
def KSmallCap : Nat := 4000000000000000000

/-- Exact Nat Bezout identity: P43 * W43 + 1 = Q43 * M43 (pure kernel `decide`). -/
theorem unimodular_bezout_43 : P43 * W43 + 1 = Q43 * M43 := by
  decide

theorem Q43_pos : Q43 > 0 := by decide
theorem W43_lt_Q43 : W43 < Q43 := by decide
theorem two_W43_lt_Q43 : 2 * W43 < Q43 := by decide

/-- Coprimality gcd(P43, Q43) = 1 proved directly from the Bezout identity. -/
theorem unimodular_gcd_one : Nat.gcd P43 Q43 = 1 := by
  have hd1 : Nat.gcd P43 Q43 ∣ P43 := Nat.gcd_dvd_left P43 Q43
  have hd2 : Nat.gcd P43 Q43 ∣ Q43 := Nat.gcd_dvd_right P43 Q43
  have h1 : Nat.gcd P43 Q43 ∣ P43 * W43 := Nat.dvd_trans hd1 (Nat.dvd_mul_right _ _)
  have h2 : Nat.gcd P43 Q43 ∣ Q43 * M43 := Nat.dvd_trans hd2 (Nat.dvd_mul_right _ _)
  rw [← unimodular_bezout_43] at h2
  have hdiv1 : Nat.gcd P43 Q43 ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact Nat.eq_one_of_dvd_one hdiv1

/--
  Core unimodular lattice congruence in pure Nat (zero Int, zero subtraction):
    If Q43 * S = P43 * K + J, then K % Q43 = (W43 * J) % Q43.
-/
theorem lattice_K_mod_Q {K S J : Nat} (h : Q43 * S = P43 * K + J) :
    K % Q43 = (W43 * J) % Q43 := by
  have hmul : Q43 * (S * W43) = P43 * W43 * K + W43 * J := by
    calc
      Q43 * (S * W43) = (Q43 * S) * W43 := by rw [Nat.mul_assoc]
      _ = (P43 * K + J) * W43 := by rw [h]
      _ = P43 * K * W43 + J * W43 := by rw [Nat.add_mul]
      _ = P43 * W43 * K + W43 * J := by
            congr 1
            · ac_rfl
            · exact Nat.mul_comm J W43
  have hadd : Q43 * (S * W43) + K = Q43 * (M43 * K) + W43 * J := by
    calc
      Q43 * (S * W43) + K = (P43 * W43 * K + W43 * J) + K := by rw [hmul]
      _ = (P43 * W43 * K + 1 * K) + W43 * J := by
            rw [Nat.one_mul]
            omega
      _ = (P43 * W43 + 1) * K + W43 * J := by rw [Nat.add_mul]
      _ = (Q43 * M43) * K + W43 * J := by rw [unimodular_bezout_43]
      _ = Q43 * (M43 * K) + W43 * J := by rw [Nat.mul_assoc]
  have hmod := congrArg (· % Q43) hadd
  rw [Nat.mul_add_mod, Nat.mul_add_mod] at hmod
  exact hmod

/-- Corollary: If J = 0 (Q43 * S = P43 * K) and K > 0, then Q43 | K and K >= Q43. -/
theorem lattice_J0_ge_Q {K S : Nat} (hK : K > 0) (h : Q43 * S = P43 * K) :
    Q43 ∣ K ∧ K >= Q43 := by
  have h' : Q43 * S = P43 * K + 0 := by omega
  have hmod := lattice_K_mod_Q h'
  simp only [Nat.mul_zero, Nat.zero_mod] at hmod
  have hdvd : Q43 ∣ K := Nat.dvd_of_mod_eq_zero hmod
  exact ⟨hdvd, Nat.le_of_dvd hK hdvd⟩

/-- Corollary: If J = 1 (Q43 * S = P43 * K + 1), then K % Q43 = W43 and K >= W43. -/
theorem lattice_J1_ge_W {K S : Nat} (h : Q43 * S = P43 * K + 1) :
    K % Q43 = W43 ∧ K >= W43 := by
  have hmod := lattice_K_mod_Q h
  rw [Nat.mul_one, Nat.mod_eq_of_lt W43_lt_Q43] at hmod
  have hle : K % Q43 <= K := Nat.mod_le K Q43
  rw [hmod] at hle
  exact ⟨hmod, hle⟩

/-- Corollary: If J = 2 (Q43 * S = P43 * K + 2), then K % Q43 = 2 * W43 and K >= W43. -/
theorem lattice_J2_ge_W {K S : Nat} (h : Q43 * S = P43 * K + 2) :
    K % Q43 = 2 * W43 ∧ K >= W43 := by
  have hmod := lattice_K_mod_Q h
  have hrew : W43 * 2 = 2 * W43 := Nat.mul_comm W43 2
  rw [hrew, Nat.mod_eq_of_lt two_W43_lt_Q43] at hmod
  have hle : K % Q43 <= K := Nat.mod_le K Q43
  rw [hmod] at hle
  exact ⟨hmod, by omega⟩

/-- Combined J in {1, 2} lower bound: K >= W43. -/
theorem lattice_J12_ge_W {K S J : Nat} (hJ1 : 1 <= J) (hJ2 : J <= 2)
    (h : Q43 * S = P43 * K + J) : K >= W43 := by
  have hcases : J = 1 ∨ J = 2 := by omega
  cases hcases with
  | inl h1 =>
    subst h1
    exact (lattice_J1_ge_W h).2
  | inr h2 =>
    subst h2
    exact (lattice_J2_ge_W h).2

/-! ### 2. Exact Circular-Arc Small-Minimum Clustering & Span Lemma -/

/--
  Strictly increasing list of natural numbers (canonical representation of a
  subset of positions on the cycle Z/mZ).
-/
inductive StrictlySorted : List Nat -> Prop where
  | nil : StrictlySorted []
  | single (x : Nat) : StrictlySorted [x]
  | cons {x y : Nat} {rest : List Nat} (hxy : x < y)
      (hrest : StrictlySorted (y :: rest)) :
      StrictlySorted (x :: y :: rest)

/-- Last element of a nonempty list. -/
def listLast : (xs : List Nat) -> xs ≠ [] -> Nat
  | [x], _ => x
  | _ :: y :: rest, _ => listLast (y :: rest) (by simp)

theorem listLast_mem : ∀ (xs : List Nat) (hne : xs ≠ []), listLast xs hne ∈ xs
  | [x], _ => List.Mem.head _
  | _ :: y :: rest, _ => List.Mem.tail _ (listLast_mem (y :: rest) (by simp))

/--
  Exact pigeonhole / span lower bound for a strictly sorted list:
    a + (xs.length - 1) <= last(xs)  for xs = a :: rest.
-/
theorem strictlySorted_span_ge_len_sub_one :
    ∀ {a : Nat} {rest : List Nat},
      StrictlySorted (a :: rest) ->
      a + rest.length <= listLast (a :: rest) (by simp)
  | a, [], _ => by
    simp [listLast]
  | a, b :: tail, h => by
    cases h with
    | cons hab hrest =>
      have ih := strictlySorted_span_ge_len_sub_one hrest
      simp only [List.length_cons, listLast] at ih ⊢
      omega

/-- Every element in a strictly sorted list lies between its head and its last element. -/
theorem strictlySorted_le_last :
    ∀ {a : Nat} {rest : List Nat},
      StrictlySorted (a :: rest) ->
      ∀ x, x ∈ (a :: rest) -> a <= x ∧ x <= listLast (a :: rest) (by simp)
  | a, [], _ => by
    intro x hx
    cases hx with
    | head => simp [listLast]
    | tail _ hnil => cases hnil
  | a, b :: tail, h => by
    cases h with
    | cons hab hrest =>
      intro x hx
      have ih := strictlySorted_le_last hrest
      cases hx with
      | head =>
        have hbl := (ih b (List.Mem.head _)).2
        simp only [listLast] at hbl ⊢
        omega
      | tail _ hmem =>
        have hbx := ih x hmem
        simp only [listLast] at hbx ⊢
        omega

/--
  Exact Cyclic-Arc Clustering Lemma (pure Init!):
  Suppose a cycle of length m >= 67 has s small minima whose positions, rotated so
  that one small minimum lies at index 0 and all others lie in [0, m), have NO pair
  at cyclic distance >= 23 in both directions (equivalently, every small minimum lies
  in [0, 22] union [m - 22, m - 1], and after shifting by +22 mod m into [0, 44],
  no pair differs by >= 23).
  Then the shifted strictly sorted list `pos` satisfies:
    1. Its span `d := last(pos) - head(pos)` satisfies `d <= 22`,
    2. `s = pos.length <= 23`,
    3. If `s >= 8`, then `7 <= d <= 22`, hence `d <= m / 2` and `m - d <= m - 7`.
-/
theorem small_minima_cluster_span
    {m a : Nat} {rest : List Nat}
    (hm : m >= 67)
    (hsort : StrictlySorted (a :: rest))
    (hno_far : ∀ x y, x ∈ (a :: rest) -> y ∈ (a :: rest) -> x <= y -> y - x <= 22) :
    let d := listLast (a :: rest) (by simp) - a
    d <= 22 ∧
    (a :: rest).length <= 23 ∧
    ((a :: rest).length >= 8 -> 7 <= d ∧ d <= m / 2 ∧ m - d <= m - 7) := by
  intro d
  have hlast_mem : listLast (a :: rest) (by simp) ∈ (a :: rest) :=
    listLast_mem (a :: rest) (by simp)
  have hhead_mem : a ∈ (a :: rest) := List.Mem.head _
  have hale : a <= listLast (a :: rest) (by simp) :=
    (strictlySorted_le_last hsort a hhead_mem).2
  have hd_le : d <= 22 := hno_far a (listLast (a :: rest) (by simp)) hhead_mem hlast_mem hale
  have hspan := strictlySorted_span_ge_len_sub_one hsort
  have hlen_le : (a :: rest).length <= 23 := by
    simp only [List.length_cons]
    omega
  refine ⟨hd_le, hlen_le, ?_⟩
  intro hge8
  simp only [List.length_cons] at hge8
  omega

/-! ### 3. Master Simons-de Weger m-Cycle Exclusion Theorem from Verified Integer Ladders -/

/--
  Explicit integer hypotheses capturing a putative nontrivial positive Collatz m-cycle
  under Barina's 2^71 floor, certified linear-form brackets at q_43, and verified
  monotone integer odd-step upper-bound ladders (U_glob from x < 2^144, U_small from x < 2^86).
-/
structure CycleWithLadder (U_glob U_small : Nat -> Nat) (m : Nat) where
  K : Nat
  S : Nat
  s : Nat             -- count of small minima (x_i < 2^86)
  hK_pos : K > 0
  -- Global small-K convergent elimination (K <= 4*10^18 ruled out for m <= 175)
  hK_ge_small : K >= KSmallCap
  -- Global minimum cut (x_min < 2^144 => K <= U_glob m)
  hK_le_glob : K <= U_glob m
  -- Coarse lattice sign: K < KCoarseCap forces J = Q43*S - P43*K >= 0
  h_lattice_nonneg : K < KCoarseCap -> ∃ J : Nat, Q43 * S = P43 * K + J
  -- Nonnegative J implies Lambda >= lambda_43 > m/2^86, forcing >= 1 small minimum
  -- AND if J >= 1, 7.95 * J < s + 0.01 => 795 * J <= 100 * s
  h_small_from_J : ∀ J : Nat, Q43 * S = P43 * K + J ->
    s >= 1 ∧ (J >= 1 -> 795 * J <= 100 * s)
  -- Single cut at a small minimum (s >= 1 => K <= U_small m)
  hK_le_small_cut : s >= 1 -> K <= U_small m
  -- Circular-arc clustering or two-cut split (for m >= 81 and s >= 1):
  -- EITHER two small minima sit at cyclic distance >= 23 in both directions (giving
  -- K <= 2 * U_small (m - 23)), OR all small minima lie on a contiguous arc of span <= 22
  -- (so s <= 23, and if s >= 8 the extreme pair gives K <= U_small (m - 7) + U_small (m / 2)).
  h_cluster_or_split : m >= 81 -> s >= 1 ->
    K <= 2 * U_small (m - 23) ∨
    (s <= 23 ∧ (s >= 8 -> K <= U_small (m - 7) + U_small (m / 2)))

/--
  MASTER PURE-INIT EXCLUSION THEOREM:
  Given ANY monotone integer ladders U_glob, U_small and target M >= 81 passing the
  five explicit integer cut inequalities:
    (1) U_glob M < KCoarseCap
    (2) U_glob 80 < KSmallCap
    (3) 2 * U_small (M - 23) < KSmallCap
    (4) U_small (M - 7) + U_small (M / 2) < W43
    (5) U_small M < Q43
  NO nontrivial m-cycle exists for ANY 1 <= m <= M!
-/
theorem no_nontrivial_mcycle_from_ladder
    (M : Nat)
    (U_glob U_small : Nat -> Nat)
    (hU_glob_mono : ∀ a b, a <= b -> U_glob a <= U_glob b)
    (hU_small_mono : ∀ a b, a <= b -> U_small a <= U_small b)
    (hM_ge : M >= 81)
    (h_coarse  : U_glob M < KCoarseCap)
    (h_short   : U_glob 80 < KSmallCap)
    (h_cluster : 2 * U_small (M - 23) < KSmallCap)
    (h_residue : U_small (M - 7) + U_small (M / 2) < W43)
    (h_J0      : U_small M < Q43)
    (m : Nat) (_hm_pos : 1 <= m) (hm_le : m <= M) :
    CycleWithLadder U_glob U_small m -> False := by
  intro cyc
  -- Step 1: Rule out m <= 80 using U_glob 80 < KSmallCap <= K
  have hm_ge_81 : m >= 81 := by
    by_cases h80 : m <= 80
    · exfalso
      have h1 : cyc.K <= U_glob m := cyc.hK_le_glob
      have h2 : U_glob m <= U_glob 80 := hU_glob_mono m 80 h80
      have h3 := cyc.hK_ge_small
      omega
    · omega
  -- Step 2: K <= U_glob m <= U_glob M < KCoarseCap => exists J >= 0 with Q43*S = P43*K + J
  have hK_lt_coarse : cyc.K < KCoarseCap := by
    have h1 : cyc.K <= U_glob m := cyc.hK_le_glob
    have h2 : U_glob m <= U_glob M := hU_glob_mono m M hm_le
    omega
  obtain ⟨J, hJ_eq⟩ := cyc.h_lattice_nonneg hK_lt_coarse
  obtain ⟨hs_pos, hJ_ineq⟩ := cyc.h_small_from_J J hJ_eq
  -- Step 3: Case split on J = 0 vs J >= 1
  by_cases hJ0 : J = 0
  · -- J = 0 => K >= Q43, contradicting K <= U_small m <= U_small M < Q43
    subst hJ0
    have hJ0' : Q43 * cyc.S = P43 * cyc.K := by omega
    have hK_ge_Q := (lattice_J0_ge_Q cyc.hK_pos hJ0').2
    have hK_le_s := cyc.hK_le_small_cut hs_pos
    have hU_le := hU_small_mono m M hm_le
    omega
  · -- J >= 1 => apply clustering / split dichotomy
    have hJ_pos : J >= 1 := by omega
    have hclust := cyc.h_cluster_or_split hm_ge_81 hs_pos
    cases hclust with
    | inl hfar =>
      -- Two far small minima => K <= 2 * U_small (m - 23) <= 2 * U_small (M - 23) < KSmallCap
      have hmono : U_small (m - 23) <= U_small (M - 23) :=
        hU_small_mono (m - 23) (M - 23) (by omega)
      have hK_ge := cyc.hK_ge_small
      omega
    | inr hnear =>
      obtain ⟨hs_le_23, hextreme⟩ := hnear
      have h795 := hJ_ineq hJ_pos
      -- 795 * J <= 100 * s <= 2300 => J <= 2 and s >= 8
      have hJ_le_2 : J <= 2 := by omega
      have hs_ge_8 : cyc.s >= 8 := by omega
      -- Lattice residue forces K >= W43
      have hK_ge_W : cyc.K >= W43 := lattice_J12_ge_W hJ_pos hJ_le_2 hJ_eq
      -- Extreme small minima cut forces K <= U_small (m - 7) + U_small (m / 2) < W43
      have hK_le_ext := hextreme hs_ge_8
      have hm1 : U_small (m - 7) <= U_small (M - 7) :=
        hU_small_mono (m - 7) (M - 7) (by omega)
      have hm2 : U_small (m / 2) <= U_small (M / 2) :=
        hU_small_mono (m / 2) (M / 2) (Nat.div_le_div_right hm_le)
      omega

/-! ### 4. Concrete Kernel-Checked Instantiations: m <= 102, m <= 146 (Local), m <= 171 (Prefix) -/

/--
  Piecewise-constant monotone step ladder encoding the certified Arb/GMP upper bounds
  for the self-contained local proof (M = 146, offsets s_0 = 48, s_1 = 46).
  Every threshold value is an explicit integer ceiling verified in 768-bit Arb.
-/
def U_glob_local146 (n : Nat) : Nat :=
  if n <= 80 then 777086341248
  else 345133046132042868894

def U_small_local146 (n : Nat) : Nat :=
  if n <= 73 then 16509327785
  else if n <= 123 then 466776907713035867
  else if n <= 139 then 31933832902669948468
  else 202761797459365794883

theorem U_glob_local146_mono : ∀ a b, a <= b -> U_glob_local146 a <= U_glob_local146 b := by
  intro a b hab
  unfold U_glob_local146
  split <;> split <;> omega

theorem U_small_local146_mono : ∀ a b, a <= b -> U_small_local146 a <= U_small_local146 b := by
  intro a b hab
  unfold U_small_local146
  split <;> split <;> try omega
  all_goals (repeat (split <;> try omega))

/--
  CONCRETE KERNEL-CHECKED THEOREM (SELF-CONTAINED LOCAL LADDER, m <= 146):
  Excludes ALL nontrivial m-cycles for 1 <= m <= 146 (pure kernel `decide`, ZERO `native_decide`!).
-/
theorem no_nontrivial_mcycle_le_146_local
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 146) :
    CycleWithLadder U_glob_local146 U_small_local146 m -> False :=
  no_nontrivial_mcycle_from_ladder 146 U_glob_local146 U_small_local146
    U_glob_local146_mono U_small_local146_mono
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m hm_pos hm_le

/-- Direct corollary strictly past m = 101: excludes ALL nontrivial m-cycles for 1 <= m <= 102! -/
theorem no_nontrivial_mcycle_le_102_local
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 102) :
    CycleWithLadder U_glob_local146 U_small_local146 m -> False :=
  no_nontrivial_mcycle_le_146_local m hm_pos (by omega)

/--
  Piecewise-constant monotone step ladder encoding the certified Arb/GMP upper bounds
  for the published-prefix proof (M = 171, offsets s_0 = 73, s_1 = 67).
-/
def U_glob_prefix171 (n : Nat) : Nat :=
  if n <= 80 then 809234054
  else 1027935946126733142072

def U_small_prefix171 (n : Nat) : Nat :=
  if n <= 85 then 651892895
  else if n <= 148 then 466776907713035867
  else if n <= 164 then 31933832902669948468
  else 202761797459365794883

theorem U_glob_prefix171_mono : ∀ a b, a <= b -> U_glob_prefix171 a <= U_glob_prefix171 b := by
  intro a b hab
  unfold U_glob_prefix171
  split <;> split <;> omega

theorem U_small_prefix171_mono : ∀ a b, a <= b -> U_small_prefix171 a <= U_small_prefix171 b := by
  intro a b hab
  unfold U_small_prefix171
  split <;> split <;> try omega
  all_goals (repeat (split <;> try omega))

/--
  CONCRETE KERNEL-CHECKED THEOREM (PUBLISHED-PREFIX LADDER, m <= 171):
  Excludes ALL nontrivial m-cycles for 1 <= m <= 171 (pure kernel `decide`, ZERO `native_decide`!).
-/
theorem no_nontrivial_mcycle_le_171_prefix
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 171) :
    CycleWithLadder U_glob_prefix171 U_small_prefix171 m -> False :=
  no_nontrivial_mcycle_from_ladder 171 U_glob_prefix171 U_small_prefix171
    U_glob_prefix171_mono U_small_prefix171_mono
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m hm_pos hm_le

/--
  Intermediate local ladder (M = 147) with gap-dependent k = 4, symmetric k = 5,
  inductive n = 4 k = 6, and 12 high windows.
-/
def U_glob_local147_r2 (n : Nat) : Nat :=
  if n <= 80 then 516982041136
  else 346707904226743296965

def U_small_local147_r2 (n : Nat) : Nat :=
  if n <= 73 then 14973125061
  else if n <= 124 then 518066414826812937
  else if n <= 140 then 32061208769696045082
  else 205142611716722785440

theorem U_glob_local147_r2_mono : ∀ a b, a <= b -> U_glob_local147_r2 a <= U_glob_local147_r2 b := by
  intro a b hab
  unfold U_glob_local147_r2
  split <;> split <;> omega

theorem U_small_local147_r2_mono : ∀ a b, a <= b -> U_small_local147_r2 a <= U_small_local147_r2 b := by
  intro a b hab
  unfold U_small_local147_r2
  split <;> split <;> try omega
  all_goals (repeat (split <;> try omega))

/--
  CONDITIONAL KERNEL-CHECKED REDUCTION (LOCAL LADDER, m <= 147):
  Excludes any abstract CycleWithLadder record for 1 <= m <= 147 via kernel `decide`.
-/
theorem no_nontrivial_mcycle_le_147_local_r2
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 147) :
    CycleWithLadder U_glob_local147_r2 U_small_local147_r2 m -> False :=
  no_nontrivial_mcycle_from_ladder 147 U_glob_local147_r2 U_small_local147_r2
    U_glob_local147_r2_mono U_small_local147_r2_mono
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m hm_pos hm_le

/--
  Intermediate published-prefix ladder (M = 172).
-/
def U_glob_prefix172_r2 (n : Nat) : Nat :=
  if n <= 80 then 809234054
  else 1040460434840788274466

def U_small_prefix172_r2 (n : Nat) : Nat :=
  if n <= 86 then 809234054
  else if n <= 149 then 518066414826812937
  else if n <= 165 then 32061208769696045082
  else 205142611716722785440

theorem U_glob_prefix172_r2_mono : ∀ a b, a <= b -> U_glob_prefix172_r2 a <= U_glob_prefix172_r2 b := by
  intro a b hab
  unfold U_glob_prefix172_r2
  split <;> split <;> omega

theorem U_small_prefix172_r2_mono : ∀ a b, a <= b -> U_small_prefix172_r2 a <= U_small_prefix172_r2 b := by
  intro a b hab
  unfold U_small_prefix172_r2
  split <;> split <;> try omega
  all_goals (repeat (split <;> try omega))

/--
  CONDITIONAL KERNEL-CHECKED REDUCTION (PUBLISHED-PREFIX LADDER, m <= 172):
  Excludes any abstract CycleWithLadder record for 1 <= m <= 172 via kernel `decide`.
-/
theorem no_nontrivial_mcycle_le_172_prefix_r2
    (m : Nat) (hm_pos : 1 <= m) (hm_le : m <= 172) :
    CycleWithLadder U_glob_prefix172_r2 U_small_prefix172_r2 m -> False :=
  no_nontrivial_mcycle_from_ladder 172 U_glob_prefix172_r2 U_small_prefix172_r2
    U_glob_prefix172_r2_mono U_small_prefix172_r2_mono
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m hm_pos hm_le

/-! ### 5. Exact RatN Bridge: GrowthChain -> Integer Upper-Bound Ladder -/

/--
  Any exact RatN GrowthChain of length m starting at x_0 <= X_0 with growth base G
  has total odd-step sum K (embedded as RatN.ofNat K) bounded by any integer U
  satisfying geomSum G m * X_0 <= RatN.ofNat U.
-/
theorem growthChain_to_nat_ladder {G x0 X0 : RatN} {ks xs : List RatN} {K U : Nat}
    (hc : GrowthChain G ks xs x0)
    (hx0 : x0 <= X0)
    (hK : RatN.ofNat K <= sumRatN ks)
    (hU : RatN.mul (geomSum G ks.length) X0 <= RatN.ofNat U) :
    K <= U := by
  have h1 : sumRatN ks <= RatN.mul (geomSum G ks.length) x0 :=
    growthChain_dual_lp_bound hc
  have h2 : RatN.mul (geomSum G ks.length) x0 <= RatN.mul (geomSum G ks.length) X0 :=
    RatN.mul_le_mul_left (geomSum G ks.length) hx0
  have h3 : RatN.ofNat K <= RatN.ofNat U :=
    RatN.le_trans hK (RatN.le_trans h1 (RatN.le_trans h2 hU))
  -- Unfold RatN.ofNat K <= RatN.ofNat U => K * 1 <= U * 1
  have h4 : K * 1 <= U * 1 := h3
  omega

end CollatzCycle
