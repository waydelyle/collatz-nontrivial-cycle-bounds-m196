/-
  CollatzCycle/IncomingDeterminant.lean
  Pure Init-only Lean 4.37.1 formalization (ZERO Mathlib, ZERO sorry,
  ZERO native_decide, standard axioms only) of the arithmetic core of the
  Elementary Incoming-Run Determinant Lemma (`paper/INCOMING.md`):
    1. Exact 3-adic valuation `v3`, factorial 3-adic valuation `v3Fact`,
       Legendre's recurrence `v3Fact n = n / 3 + v3Fact (n / 3)`,
       exact divisibility `3 ^ (v3Fact n) | natFact n`, and Legendre's
       universal upper bound `2 * v3Fact n <= n` (i.e. `v3Fact n <= n / 2`).
    2. Exact determinant 3-adic valuation monotonicity bound in Nat with
       explicit zero-underflow proofs for both sides:
         for p <= N and N >= 2 * A,
           N * (N - 1) - 2 * N * (A - 1) <= p * (p - 1) + 4 * (N - p) * N - 2 * p * (A - 1).
    3. Exact numerical certificates (`A = 2*10^9, B = 1000, N = 2*10^12,
       R = 8*10^7, S = 4*10^5, ellCap = 12*10^40`):
         (a) Grid rank inequality: (R * S - A - B) ^ 2 > 8 * R * S * A * B
         (b) Short-ell & coordinate bit bounds: 2 * R + 494 < N,
             R + ellCap * S < 2 ^ 156, N < 2 ^ 41
         (c) Height-vs-3-adic-valuation contradiction:
             2 * N * (41 + 156 * A + (2 * R + 494 * S) * B)
               < 3 * (N * (N - 1) / 4 - N * (A - 1) / 2),
             together with the exact exponential consequence `2 ^ bits < 3 ^ val`
             (via 3^2 > 2^3) ruling out any nonzero integer determinant D
             with D < 2 ^ bits and 3 ^ val | D!
-/

import CollatzCycle.Basic

namespace CollatzCycle

/-! ### 1. Exact 3-Adic Valuation & Legendre's Bound `2 * v3Fact n <= n` -/

/-- Exact 3-adic valuation v_3(k) for k : Nat (with convention v3 0 = 0). -/
def v3 (k : Nat) : Nat :=
  if h : k > 0 ∧ k % 3 = 0 then
    1 + v3 (k / 3)
  else
    0
termination_by k
decreasing_by omega

theorem v3_zero : v3 0 = 0 := by
  rw [v3]
  simp

theorem v3_mul_three {k : Nat} (hk : k > 0) : v3 (3 * k) = 1 + v3 k := by
  rw [v3]
  have hcond : 3 * k > 0 ∧ (3 * k) % 3 = 0 := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : 3 * k / 3 = k := by omega
  rw [hdiv]

theorem v3_of_mod_ne_zero {k : Nat} (h : k % 3 ≠ 0) : v3 k = 0 := by
  rw [v3]
  have hcond : ¬ (k > 0 ∧ k % 3 = 0) := by omega
  simp only [hcond, ↓reduceDIte]

/-- Exact divisibility: for every k > 0, 3 ^ (v3 k) divides k. -/
theorem three_pow_v3_dvd : ∀ k : Nat, k > 0 -> 3 ^ v3 k ∣ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hmod : k % 3 = 0
    · have hpos : k / 3 > 0 := by omega
      have hlt : k / 3 < k := by omega
      have hv : v3 k = 1 + v3 (k / 3) := by
        rw [v3]
        have hcond : k > 0 ∧ k % 3 = 0 := ⟨hk, hmod⟩
        simp only [hcond, and_self, ↓reduceDIte]
      rw [hv, Nat.pow_add, Nat.pow_one]
      obtain ⟨m, hm⟩ := ih (k / 3) hlt hpos
      refine ⟨m, ?_⟩
      have hk3 : k = 3 * (k / 3) := by omega
      have h3m : 3 * (k / 3) = 3 * (3 ^ v3 (k / 3) * m) := congrArg (3 * ·) hm
      calc
        k = 3 * (k / 3) := hk3
        _ = 3 * (3 ^ v3 (k / 3) * m) := h3m
        _ = 3 * 3 ^ v3 (k / 3) * m := (Nat.mul_assoc 3 (3 ^ v3 (k / 3)) m).symm
    · rw [v3_of_mod_ne_zero hmod, Nat.pow_zero]
      exact Nat.one_dvd k

/-- Factorial in pure Init Nat. -/
def natFact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- 3-adic valuation of n!, defined inductively by v3Fact (n + 1) = v3Fact n + v3 (n + 1). -/
def v3Fact : Nat -> Nat
  | 0 => 0
  | n + 1 => v3Fact n + v3 (n + 1)

/-- Legendre recursive sum sum_{l >= 1} floor(n / 3^l). -/
def v3Legendre (n : Nat) : Nat :=
  if h : n = 0 then 0
  else n / 3 + v3Legendre (n / 3)
termination_by n
decreasing_by omega

/-- Exact divisibility: 3 ^ (v3Fact n) divides n! for all n : Nat. -/
theorem three_pow_v3Fact_dvd_natFact (n : Nat) : 3 ^ v3Fact n ∣ natFact n := by
  induction n with
  | zero =>
    simp [v3Fact, natFact]
  | succ k ih =>
    simp only [v3Fact, natFact]
    rw [Nat.pow_add, Nat.mul_comm (3 ^ v3Fact k) (3 ^ v3 (k + 1))]
    exact Nat.mul_dvd_mul (three_pow_v3_dvd (k + 1) (by omega)) ih

/-- Step lemma: v3Fact on each residue class modulo 3. -/
theorem v3Fact_three_mul (q : Nat) :
    v3Fact (3 * q) = q + v3Fact q ∧
    v3Fact (3 * q + 1) = q + v3Fact q ∧
    v3Fact (3 * q + 2) = q + v3Fact q := by
  induction q with
  | zero =>
    have h1 : v3 1 = 0 := v3_of_mod_ne_zero (by omega)
    have h2 : v3 2 = 0 := v3_of_mod_ne_zero (by omega)
    simp [v3Fact, h1, h2]
  | succ k ih =>
    obtain ⟨_, _, h2⟩ := ih
    have hstep0 : v3Fact (3 * (k + 1)) = (k + 1) + v3Fact (k + 1) := by
      have heq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
      rw [heq, v3Fact, ← heq, h2, v3_mul_three (by omega)]
      simp only [v3Fact]
      omega
    have hv1 : v3 (3 * (k + 1) + 1) = 0 := v3_of_mod_ne_zero (by omega)
    have hv2 : v3 (3 * (k + 1) + 2) = 0 := v3_of_mod_ne_zero (by omega)
    have hstep1 : v3Fact (3 * (k + 1) + 1) = (k + 1) + v3Fact (k + 1) := by
      rw [v3Fact, hstep0, hv1, Nat.add_zero]
    have hstep2 : v3Fact (3 * (k + 1) + 2) = (k + 1) + v3Fact (k + 1) := by
      rw [v3Fact, hstep1, hv2, Nat.add_zero]
    exact ⟨hstep0, hstep1, hstep2⟩

/-- Legendre's exact recurrence for p = 3: v3Fact n = n / 3 + v3Fact (n / 3). -/
theorem v3Fact_legendre_rec (n : Nat) : v3Fact n = n / 3 + v3Fact (n / 3) := by
  obtain ⟨h0, h1, h2⟩ := v3Fact_three_mul (n / 3)
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hr0 | hr1 | hr2
  · have hn : n = 3 * (n / 3) := by omega
    conv => lhs; rw [hn]
    exact h0
  · have hn : n = 3 * (n / 3) + 1 := by omega
    conv => lhs; rw [hn]
    exact h1
  · have hn : n = 3 * (n / 3) + 2 := by omega
    conv => lhs; rw [hn]
    exact h2

/-- Equivalence between inductive factorial valuation and Legendre's sum. -/
theorem v3Fact_eq_v3Legendre : ∀ n : Nat, v3Fact n = v3Legendre n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [v3Legendre]
      simp [v3Fact]
    · rw [v3Fact_legendre_rec n, v3Legendre]
      simp only [h0, ↓reduceDIte]
      have hlt : n / 3 < n := by omega
      rw [ih (n / 3) hlt]

/--
  LEGENDRE'S 3-ADIC VALUATION UPPER BOUND (for ALL n : Nat):
    2 * v3Fact n <= n   (equivalently, v_3(n!) <= floor(n / 2)).
-/
theorem two_mul_v3Fact_le : ∀ n : Nat, 2 * v3Fact n <= n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp [v3Fact]
    · have hlt : n / 3 < n := by omega
      have hih := ih (n / 3) hlt
      rw [v3Fact_legendre_rec n]
      omega

theorem v3Fact_le_half (n : Nat) : v3Fact n <= n / 2 := by
  have h := two_mul_v3Fact_le n
  omega

/-! ### 2. Determinant 3-Adic Valuation Monotonicity (Zero Underflow in Nat) -/

/-- Core quadratic monotonicity: for p <= N, N*(N - 1) <= p*(p - 1) + 4*(N - p)*N. -/
theorem det_quad_mono {p N : Nat} (hp : p <= N) :
    N * (N - 1) <= p * (p - 1) + 4 * (N - p) * N := by
  let d := N - p
  have hd : N - p = d := rfl
  rw [hd]
  have hN : N = p + d := by omega
  cases p with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    have h1 : N * (N - 1) <= N * N := Nat.mul_le_mul_left N (by omega)
    have h2 : d = N := by omega
    rw [h2]
    have h3 : N * N <= 4 * N * N := by
      have : 1 * N <= 4 * N := Nat.mul_le_mul_right N (by decide)
      calc
        N * N = (1 * N) * N := by rw [Nat.one_mul]
        _ <= (4 * N) * N := Nat.mul_le_mul_right N this
    exact Nat.le_trans h1 h3
  | succ k =>
    have hN1 : N - 1 = k + d := by omega
    have hpk : k + 1 - 1 = k := by omega
    rw [hpk]
    have hexpand : N * (N - 1) = (k + 1) * k + (k + 1) * d + d * k + d * d := by
      calc
        N * (N - 1) = (k + 1 + d) * (k + d) := by rw [hN1, hN]
        _ = (k + 1) * (k + d) + d * (k + d) := by rw [Nat.add_mul]
        _ = ((k + 1) * k + (k + 1) * d) + (d * k + d * d) := by rw [Nat.mul_add, Nat.mul_add]
        _ = (k + 1) * k + (k + 1) * d + d * k + d * d := by omega
    have hb1 : (k + 1) * d <= d * N := by
      rw [Nat.mul_comm (k + 1) d]
      exact Nat.mul_le_mul_left d (by omega)
    have hb2 : d * k <= d * N := Nat.mul_le_mul_left d (by omega)
    have hb3 : d * d <= d * N := Nat.mul_le_mul_left d (by omega)
    have h4 : 4 * d * N = d * N + d * N + d * N + d * N := by
      calc
        4 * d * N = (d + d + d + d) * N := by
          congr 1
          omega
        _ = d * N + d * N + d * N + d * N := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega

/-- No-underflow guarantee for the RHS: 2 * N * (A - 1) <= N * (N - 1) whenever N >= 2 * A. -/
theorem det_val_no_underflow_rhs {N A : Nat} (hNA : N >= 2 * A) :
    2 * N * (A - 1) <= N * (N - 1) := by
  have hrew : 2 * N * (A - 1) = N * (2 * (A - 1)) := by
    calc
      2 * N * (A - 1) = N * 2 * (A - 1) := by rw [Nat.mul_comm 2 N]
      _ = N * (2 * (A - 1)) := by rw [Nat.mul_assoc]
  rw [hrew]
  cases A with
  | zero =>
    simp
  | succ a =>
    exact Nat.mul_le_mul_left N (by omega)

/-- No-underflow guarantee for the LHS: 2 * p * (A - 1) <= p*(p - 1) + 4*(N - p)*N. -/
theorem det_val_no_underflow_lhs {p N A : Nat} (hp : p <= N) (hNA : N >= 2 * A) :
    2 * p * (A - 1) <= p * (p - 1) + 4 * (N - p) * N := by
  have h1 : 2 * p * (A - 1) <= 2 * N * (A - 1) :=
    Nat.mul_le_mul_right (A - 1) (Nat.mul_le_mul_left 2 hp)
  exact Nat.le_trans h1 (Nat.le_trans (det_val_no_underflow_rhs hNA) (det_quad_mono hp))

/--
  EXACT DETERMINANT VALUATION MONOTONICITY BOUND IN NAT (ZERO UNDERFLOW):
  For all p <= N and N >= 2 * A:
    N * (N - 1) - 2 * N * (A - 1) <= p * (p - 1) + 4 * (N - p) * N - 2 * p * (A - 1).
-/
theorem det_val_mono_nat {p N A : Nat} (hp : p <= N) (hNA : N >= 2 * A) :
    N * (N - 1) - 2 * N * (A - 1) <=
      p * (p - 1) + 4 * (N - p) * N - 2 * p * (A - 1) := by
  have hq := det_quad_mono hp
  have hrhs := det_val_no_underflow_rhs hNA
  have hpA : 2 * p * (A - 1) <= 2 * N * (A - 1) :=
    Nat.mul_le_mul_right (A - 1) (Nat.mul_le_mul_left 2 hp)
  omega

/-- Divided-by-4 corollary in Nat. -/
theorem det_val_mono_div4 {p N A : Nat} (hp : p <= N) (hNA : N >= 2 * A) :
    (N * (N - 1) - 2 * N * (A - 1)) / 4 <=
      (p * (p - 1) + 4 * (N - p) * N - 2 * p * (A - 1)) / 4 :=
  Nat.div_le_div_right (det_val_mono_nat hp hNA)

/-! ### 3. Power Comparison via 3^2 > 2^3 & Divisibility-vs-Size Contradiction -/

theorem three_sq_gt_two_cube : 2 ^ 3 < 3 ^ 2 := by decide

theorem nat_pow_le_pow_left {a b : Nat} (hab : a <= b) : ∀ n : Nat, a ^ n <= b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_pow_left hab n) hab

theorem two_pow_three_mul_le_three_pow_two_mul (v : Nat) :
    2 ^ (3 * v) <= 3 ^ (2 * v) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  exact nat_pow_le_pow_left (by decide : 2 ^ 3 <= 3 ^ 2) v

/--
  EXACT EXPONENTIAL CONTRADICTION LEMMA (via 3^2 > 2^3):
    2 * b < 3 * v  ==>  2 ^ b < 3 ^ v.
-/
theorem two_pow_lt_three_pow_of_two_mul_lt_three_mul {b v : Nat} (h : 2 * b < 3 * v) :
    2 ^ b < 3 ^ v := by
  have h1 : 2 ^ (2 * b) < 2 ^ (3 * v) := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  have h2 : 2 ^ (2 * b) < 3 ^ (2 * v) := Nat.lt_of_lt_of_le h1 (two_pow_three_mul_le_three_pow_two_mul v)
  have hsq : (2 ^ b) ^ 2 < (3 ^ v) ^ 2 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b 2, Nat.mul_comm v 2]
    exact h2
  by_cases hge : 3 ^ v <= 2 ^ b
  · exfalso
    have hge_sq : (3 ^ v) ^ 2 <= (2 ^ b) ^ 2 := nat_pow_le_pow_left hge 2
    omega
  · omega

/--
  Any nonzero natural number D with D < 2 ^ bits and 3 ^ val | D yields a contradiction
  whenever 2 * bits < 3 * val!
-/
theorem incoming_det_contradiction {D bits val : Nat}
    (hD_pos : D > 0) (hD_lt : D < 2 ^ bits) (hdvd : 3 ^ val ∣ D)
    (hcmp : 2 * bits < 3 * val) : False := by
  have hpow := two_pow_lt_three_pow_of_two_mul_lt_three_mul hcmp
  have hle : 3 ^ val <= D := Nat.le_of_dvd hD_pos hdvd
  omega

/-! ### 4. Exact Incoming-Run Determinant Numerical Certificates -/

def incA : Nat := 2000000000
def incB : Nat := 1000
def incN : Nat := incA * incB
def incR : Nat := 80000000
def incS : Nat := 400000
def incEllCap : Nat := 12 * 10 ^ 40

theorem R4_incN_eq : incN = 2000000000000 := by decide
theorem R4_incN_ge_two_incA : incN >= 2 * incA := by decide

-- (a) Grid rank inequality: R*S > A + B and (R*S - A - B)^2 > 8*R*S*A*B
theorem R4_RS_gt_A_plus_B : incA + incB < incR * incS := by decide
theorem R4_rank_ineq : 8 * incR * incS * incA * incB < (incR * incS - incA - incB) ^ 2 := by
  decide

-- (b) Short-ell & coordinate / factorial bit-length inequalities
theorem R4_short_ell_ineq : 2 * incR + 494 < incN := by decide
theorem R4_X_lt_two_pow_156 : incR + incEllCap * incS < 2 ^ 156 := by decide
theorem R4_N_lt_two_pow_41 : incN < 2 ^ 41 := by decide

-- (c) Height-vs-3-adic-valuation contradiction (both unrounded 4x and exact div form)
def incDetBits : Nat := incN * (41 + 156 * incA + (2 * incR + 494 * incS) * incB)
def incDetVal4 : Nat := incN * (incN - 1) - 2 * incN * (incA - 1)
def incDetVal  : Nat := incN * (incN - 1) / 4 - incN * (incA - 1) / 2

theorem R4_det_bits_eq : incDetBits = 1339200000082000000000000 := by decide
theorem R4_det_val4_eq : incDetVal4 = 3992000000002000000000000 := by decide

theorem R4_height_vs_val_scaled : 8 * incDetBits < 3 * incDetVal4 := by decide
theorem R4_height_vs_val_div :
    2 * incN * (41 + 156 * incA + (2 * incR + 494 * incS) * incB) <
      3 * (incN * (incN - 1) / 4 - incN * (incA - 1) / 2) := by
  decide

/-- Exact exponential inequality `2 ^ incDetBits < 3 ^ incDetVal` (certified without blowing up 10^24-digit powers!). -/
theorem R4_two_pow_det_bits_lt_three_pow_det_val :
    2 ^ incDetBits < 3 ^ incDetVal :=
  two_pow_lt_three_pow_of_two_mul_lt_three_mul R4_height_vs_val_div

/-- Conditional Incoming-Run Determinant Contradiction from supplied positivity, size, and divisibility bounds. -/
theorem R4_incoming_det_impossible {D : Nat}
    (hD_pos : D > 0) (hD_lt : D < 2 ^ incDetBits) (hdvd : 3 ^ incDetVal ∣ D) : False :=
  incoming_det_contradiction hD_pos hD_lt hdvd R4_height_vs_val_div

end CollatzCycle
