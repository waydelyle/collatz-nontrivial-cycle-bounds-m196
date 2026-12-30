/-
  CollatzCycle/GeneralizedCycles.lean
  Pure Init-only Lean 4.37.1 formalization (ZERO Mathlib, ZERO sorry,
  ZERO native_decide, standard axioms only!) of:
    1. Exact Generalized 3n - 1 Syracuse cycle equation in pure Nat
       (zero subtraction underflow) + strict 3^K > 2^S inequality.
    2. All 4 nontrivial generalized cycle witnesses proved directly in Lean Nat:
         - 3n - 1 cycle 1: {5, 7}
         - 3n - 1 cycle 2: {17, 25, 37, 55, 41, 61, 91}
         - 5n + 1 cycle 1: {13, 33, 83}
         - 5n + 1 cycle 2: {17, 43, 27}
    3. Exact Combinatorial Binomial Bounds used in the Salikhov lcm(1..m) <= 4^m
       proof: binom(n, k) <= 2^n, binom(2r, r) <= 4^r, binom(2r+1, r) <= 4^r,
       plus kernel-checked Salikhov kernel integer constants!
    4. Exact Unimodular Convergent Chain Identities for
       q_39 = 27444133206411171953, q_41 = 77692117359936589403,
       q_43 = 205632218873398596256 (all fast kernel `decide`!).
-/

import CollatzCycle.Basic
import CollatzCycle.CertEngine
import CollatzCycle.LatticeExclusion

namespace CollatzCycle

/-! ### 1. Exact Generalized 3n - 1 Syracuse Chain & Cycle Identity -/

/--
  Generalized 3n - 1 odd-to-odd Syracuse chain in pure Nat (zero subtraction!):
    3 * x = 2 ^ a * xNext + 1.
-/
inductive SyracuseMinusChain (q d : Nat) : Nat -> List Nat -> Nat -> Prop where
  | nil (x : Nat) : SyracuseMinusChain q d x [] x
  | cons {x xNext xEnd a : Nat} {rest : List Nat}
      (hstep : q * x = 2 ^ a * xNext + d)
      (hrest : SyracuseMinusChain q d xNext rest xEnd) :
      SyracuseMinusChain q d x (a :: rest) xEnd

/--
  Exact affine chain identity for q*x - d in pure Nat:
    xEnd * 2^(sum exps) + syracuseConst q d exps = x0 * q^(exps.length).
-/
theorem syracuseMinusChain_eq {q d x0 xEnd : Nat} {exps : List Nat}
    (h : SyracuseMinusChain q d x0 exps xEnd) :
    xEnd * 2 ^ sumNat exps + syracuseConst q d exps = x0 * q ^ exps.length := by
  induction h with
  | nil x =>
    simp [sumNat, syracuseConst]
  | @cons x xNext xEnd a rest hstep hrest ih =>
    simp only [sumNat, List.length_cons, syracuseConst]
    calc
      xEnd * 2 ^ (a + sumNat rest) + (d * q ^ rest.length + 2 ^ a * syracuseConst q d rest)
          = xEnd * (2 ^ a * 2 ^ sumNat rest) + 2 ^ a * syracuseConst q d rest + d * q ^ rest.length := by
              rw [Nat.pow_add]; omega
      _ = 2 ^ a * (xEnd * 2 ^ sumNat rest + syracuseConst q d rest) + d * q ^ rest.length := by
              rw [Nat.mul_add, Nat.mul_left_comm xEnd (2 ^ a)]
      _ = 2 ^ a * (xNext * q ^ rest.length) + d * q ^ rest.length := by
              rw [ih]
      _ = (2 ^ a * xNext + d) * q ^ rest.length := by
              rw [Nat.add_mul, Nat.mul_assoc]
      _ = (q * x) * q ^ rest.length := by
              rw [← hstep]
      _ = x * (q * q ^ rest.length) := by
              rw [Nat.mul_comm q x, Nat.mul_assoc]
      _ = x * q ^ (rest.length + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm (q ^ rest.length) q]

/-- Strict exponential inequality 3^K > 2^S for any positive nonempty 3n - 1 cycle. -/
theorem syracuseMinus_three_pow_gt_two_pow {n0 a : Nat} {rest : List Nat}
    (_hn0 : n0 > 0)
    (hcyc : SyracuseMinusChain 3 1 n0 (a :: rest) n0) :
    3 ^ (a :: rest).length > 2 ^ sumNat (a :: rest) := by
  have heq := syracuseMinusChain_eq hcyc
  have hcpos : syracuseConst 3 1 (a :: rest) > 0 :=
    syracuseConst_pos (by decide) (by decide)
  have hlt : n0 * 2 ^ sumNat (a :: rest) < n0 * 3 ^ (a :: rest).length := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-! ### 2. All 4 Nontrivial Generalized Cycle Witnesses (3n - 1 and 5n + 1) -/

/-- Nontrivial 3n - 1 cycle #1: {5, 7} (exps = [1, 2], K = 2, S = 3, 3^2 > 2^3). -/
theorem witness_3nm1_5_7 : SyracuseMinusChain 3 1 5 [1, 2] 5 :=
  SyracuseMinusChain.cons (xNext := 7) (by decide)
    (SyracuseMinusChain.cons (xNext := 5) (by decide) (SyracuseMinusChain.nil 5))

/-- Nontrivial 3n - 1 cycle #2: {17, 25, 37, 55, 41, 61, 91} (exps = [1,1,1,2,1,1,4], K = 7, S = 11). -/
theorem witness_3nm1_17_cycle :
    SyracuseMinusChain 3 1 17 [1, 1, 1, 2, 1, 1, 4] 17 :=
  SyracuseMinusChain.cons (xNext := 25) (by decide)
    (SyracuseMinusChain.cons (xNext := 37) (by decide)
      (SyracuseMinusChain.cons (xNext := 55) (by decide)
        (SyracuseMinusChain.cons (xNext := 41) (by decide)
          (SyracuseMinusChain.cons (xNext := 61) (by decide)
            (SyracuseMinusChain.cons (xNext := 91) (by decide)
              (SyracuseMinusChain.cons (xNext := 17) (by decide)
                (SyracuseMinusChain.nil 17)))))))

/-- Nontrivial 5n + 1 cycle #1: {13, 33, 83} (exps = [1, 1, 5], K = 3, S = 7, 2^7 > 5^3). -/
theorem witness_5np1_13_cycle : SyracuseChain 5 1 13 [1, 1, 5] 13 :=
  SyracuseChain.cons (xNext := 33) (by decide)
    (SyracuseChain.cons (xNext := 83) (by decide)
      (SyracuseChain.cons (xNext := 13) (by decide) (SyracuseChain.nil 13)))

/-- Nontrivial 5n + 1 cycle #2: {17, 43, 27} (exps = [1, 3, 3], K = 3, S = 7, 2^7 > 5^3). -/
theorem witness_5np1_17_cycle : SyracuseChain 5 1 17 [1, 3, 3] 17 :=
  SyracuseChain.cons (xNext := 43) (by decide)
    (SyracuseChain.cons (xNext := 27) (by decide)
      (SyracuseChain.cons (xNext := 17) (by decide) (SyracuseChain.nil 17)))

/-- Direct corollary: witness_5np1_17_cycle certifies 2^7 > 5^3 via syracuseChain_eq! -/
theorem witness_5np1_17_two_pow_gt_five_pow : 2 ^ 7 > 5 ^ 3 := by
  have heq := syracuseChain_eq witness_5np1_17_cycle
  have hcpos : syracuseConst 5 1 [1, 3, 3] > 0 := syracuseConst_pos (by decide) (by decide)
  simp only [sumNat, List.length_cons, List.length_nil] at heq
  have hlt : 17 * 5 ^ 3 < 17 * 2 ^ 7 := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-! ### 3. Combinatorial Binomial Bounds (for lcm(1..m) <= 4^m) & Salikhov Constants -/

/-- Exact binomial coefficient via Pascal's recurrence (pure Init). -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [binom, ih]
    have hgt : ∀ m j, j > m -> binom m j = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        cases j with
        | zero => omega
        | succ _ => rfl
      | succ m ihm =>
        intro j hj
        cases j with
        | zero => omega
        | succ j' =>
          simp only [binom, ihm j' (by omega), ihm (j' + 1) (by omega)]
    rw [hgt k (k + 1) (by omega)]

theorem binom_gt_zero {n k : Nat} (h : k > n) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom, ih (k := k') (by omega), ih (k := k' + 1) (by omega)]

/-- Sum of binomial coefficients binom(n, 0) + ... + binom(n, m). -/
def sumBinom (n : Nat) : Nat -> Nat
  | 0 => binom n 0
  | m + 1 => sumBinom n m + binom n (m + 1)

theorem sumBinom_le_succ (n m : Nat) : sumBinom n m <= sumBinom n (m + 1) := by
  simp only [sumBinom]
  omega

theorem binom_le_sumBinom (n k m : Nat) (hkm : k <= m) : binom n k <= sumBinom n m := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    simp [sumBinom]
  | succ m ih =>
    by_cases h : k <= m
    · exact Nat.le_trans (ih h) (sumBinom_le_succ n m)
    · have hk : k = m + 1 := by omega
      subst hk
      simp only [sumBinom]
      omega

theorem sumBinom_pair_le (n k m : Nat) (hkm : k + 1 <= m) :
    binom n k + binom n (k + 1) <= sumBinom n m := by
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases h : k + 1 <= m'
    · exact Nat.le_trans (ih h) (sumBinom_le_succ n m')
    · have hk : k = m' := by omega
      subst hk
      simp only [sumBinom]
      have h1 := binom_le_sumBinom n k k (Nat.le_refl k)
      omega

/-- Exact Pascal row-sum identity: sum_{k=0}^{n} binom(n, k) = 2 ^ n. -/
theorem sumBinom_step (n m : Nat) :
    sumBinom (n + 1) (m + 1) = sumBinom n m + sumBinom n (m + 1) := by
  induction m with
  | zero =>
    simp only [sumBinom, binom, binom_zero_right]
  | succ m ih =>
    simp only [sumBinom, binom] at ih ⊢
    omega

theorem sumBinom_full (n : Nat) : sumBinom n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := sumBinom_step n n
    have hgt : binom n (n + 1) = 0 := binom_gt_zero (by omega)
    have hsn : sumBinom n (n + 1) = sumBinom n n := by
      simp only [sumBinom, hgt, Nat.add_zero]
    rw [hstep, hsn, ih, Nat.pow_succ]
    omega

/-- Elementary binomial upper bound: binom(n, k) <= 2^n. -/
theorem binom_le_two_pow (n k : Nat) : binom n k <= 2 ^ n := by
  by_cases h : k <= n
  · rw [← sumBinom_full n]
    exact binom_le_sumBinom n k n h
  · rw [binom_gt_zero (by omega)]
    exact Nat.zero_le _

/-- Symmetry of binomial coefficients: binom(n, k) = binom(n, n - k) for k <= n. -/
theorem binom_symm : ∀ n k, k <= n -> binom n k = binom n (n - k)
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by
    simp [binom_zero_right, binom_self]
  | n + 1, k + 1, hk => by
    by_cases h : k + 1 = n + 1
    · rw [h, Nat.sub_self, binom_self, binom_zero_right]
    · have hlt : k + 1 <= n := by omega
      have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      simp only [binom]
      rw [binom_symm n k (by omega), binom_symm n (k + 1) hlt, hsub2]
      exact Nat.add_comm _ _

/--
  Central Binomial Bounds for the Salikhov lcm(1..m) <= 4^m Induction:
    1. binom(2*r, r) <= 4^r
    2. binom(2*r + 1, r) <= 4^r  (using equal central pair binom(2r+1, r) = binom(2r+1, r+1)!)
-/
theorem central_binom_even_le (r : Nat) : binom (2 * r) r <= 4 ^ r := by
  have h1 : binom (2 * r) r <= 2 ^ (2 * r) := binom_le_two_pow (2 * r) r
  have h4 : 2 ^ (2 * r) = 4 ^ r := by
    rw [Nat.pow_mul]
  rw [← h4]
  exact h1

theorem central_binom_odd_le (r : Nat) : binom (2 * r + 1) r <= 4 ^ r := by
  have hsymm : binom (2 * r + 1) r = binom (2 * r + 1) (r + 1) := by
    have h := binom_symm (2 * r + 1) r (by omega)
    have hsub : 2 * r + 1 - r = r + 1 := by omega
    rw [hsub] at h
    exact h
  have hpair : binom (2 * r + 1) r + binom (2 * r + 1) (r + 1) <= sumBinom (2 * r + 1) (2 * r + 1) :=
    sumBinom_pair_le (2 * r + 1) r (2 * r + 1) (by omega)
  rw [sumBinom_full, ← hsymm] at hpair
  have hpow : 2 ^ (2 * r + 1) = 2 * 4 ^ r := by
    rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  rw [hpow] at hpair
  omega

/--
  Exact Salikhov Kernel Elementary Integer Bounds (`FOUNDATIONS.md` Section 5 &
  `arb_mcycle_engine_r2.py:124-127`), all kernel-verified via pure `decide`!
-/
theorem salikhov_unit_circle_bound : 43 ^ 6 < 2 ^ 21 * 69 ^ 2 := by decide

theorem salikhov_lower_bound_const : 4 * 16 * 40 * 1024 > 1225 ^ 2 := by decide

def salikhovIntervalCheck (u : Nat) : Bool :=
  let d1 := if u >= 25 then u - 25 else 25 - u
  let d2 := if u >= 24 then u - 24 else 24 - u
  decide ((u + 1) * max d1 d2 * (49 - u) * 128 < 1176 ^ 2)

theorem salikhov_all_49_subintervals_aux : ∀ n, n <= 49 ->
    (∀ u, u < n -> salikhovIntervalCheck u = true) ->
    ∀ u, u < n ->
      (u + 1) * max (if u >= 25 then u - 25 else 25 - u)
                    (if u >= 24 then u - 24 else 24 - u) * (49 - u) * 128 < 1176 ^ 2 := by
  intro n _ hall u hu
  have hc := hall u hu
  unfold salikhovIntervalCheck at hc
  exact of_decide_eq_true hc

def checkAllBelow : Nat -> Bool
  | 0 => true
  | n + 1 => salikhovIntervalCheck n && checkAllBelow n

theorem checkAllBelow_sound : ∀ n, checkAllBelow n = true ->
    ∀ u, u < n -> salikhovIntervalCheck u = true
  | 0, _, _, hu => by omega
  | n + 1, h, u, hu => by
    simp only [checkAllBelow, Bool.and_eq_true] at h
    by_cases hlt : u < n
    · exact checkAllBelow_sound n h.2 u hlt
    · have heq : u = n := by omega
      subst heq
      exact h.1

theorem salikhov_all_49_subintervals :
    ∀ u, u < 49 ->
      (u + 1) * max (if u >= 25 then u - 25 else 25 - u)
                    (if u >= 24 then u - 24 else 24 - u) * (49 - u) * 128 < 1176 ^ 2 :=
  salikhov_all_49_subintervals_aux 49 (Nat.le_refl 49)
    (checkAllBelow_sound 49 (by decide))

/-! ### 4. Exact Unimodular Convergent Chain q_39, q_40, q_41, q_42, q_43 -/

def Q39 : Nat := 27444133206411171953
def P39 : Nat := 43497921996957973433

def Q40 : Nat := 50247984153525417450
def P40 : Nat := 79641170620168673833

def Q41 : Nat := 77692117359936589403   -- equals W43
def P41 : Nat := 123139092617126647266  -- equals M43

def Q42 : Nat := 127940101513462006853
def P42 : Nat := 202780263237295321099

theorem Q41_eq_W43 : Q41 = W43 := rfl
theorem P41_eq_M43 : P41 = M43 := rfl

-- Exact continued-fraction recurrence relations (c_41 = c_42 = c_43 = 1):
theorem conv_rec_41 : Q41 = Q39 + Q40 ∧ P41 = P39 + P40 := by decide
theorem conv_rec_42 : Q42 = Q40 + Q41 ∧ P42 = P40 + P41 := by decide
theorem conv_rec_43 : Q43 = Q41 + Q42 ∧ P43 = P41 + P42 := by decide

-- Exact unimodular determinant / Bezout identities across the convergent chain:
theorem unimodular_39_40 : P39 * Q40 = Q39 * P40 + 1 := by decide
theorem unimodular_41_39 : P41 * Q39 + 1 = Q41 * P39 := by decide
theorem unimodular_41_42 : P41 * Q42 = Q41 * P42 + 1 := by decide
theorem unimodular_43_42 : P43 * Q42 = Q43 * P42 + 1 := by decide

theorem gcd_P39_Q39_one : Nat.gcd P39 Q39 = 1 := by
  have hd1 : Nat.gcd P39 Q39 ∣ P39 := Nat.gcd_dvd_left P39 Q39
  have hd2 : Nat.gcd P39 Q39 ∣ Q39 := Nat.gcd_dvd_right P39 Q39
  have h1 : Nat.gcd P39 Q39 ∣ P39 * Q40 := Nat.dvd_trans hd1 (Nat.dvd_mul_right _ _)
  have h2 : Nat.gcd P39 Q39 ∣ Q39 * P40 := Nat.dvd_trans hd2 (Nat.dvd_mul_right _ _)
  rw [unimodular_39_40] at h1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp h1)

theorem gcd_P41_Q41_one : Nat.gcd P41 Q41 = 1 := by
  have hd1 : Nat.gcd P41 Q41 ∣ P41 := Nat.gcd_dvd_left P41 Q41
  have hd2 : Nat.gcd P41 Q41 ∣ Q41 := Nat.gcd_dvd_right P41 Q41
  have h1 : Nat.gcd P41 Q41 ∣ P41 * Q42 := Nat.dvd_trans hd1 (Nat.dvd_mul_right _ _)
  have h2 : Nat.gcd P41 Q41 ∣ Q41 * P42 := Nat.dvd_trans hd2 (Nat.dvd_mul_right _ _)
  rw [unimodular_41_42] at h1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp h1)

end CollatzCycle
