/-
  CollatzCycle/CertEngine.lean
  Pure Init-only Lean 4.37.1 kernel-checked integer & exact rational verification
  framework (ZERO Mathlib, ZERO sorry, ZERO native_decide, standard axioms only!).

  Provides:
    1. Verified binary exponentiation `fastPow` (`fastPow a n = a ^ n`) enabling
       kernel-checked 2^S > 3^K and 2^S < 3^K certificates beyond Lean's default
       Nat.pow evaluation threshold, with ZERO native_decide.
    2. Exact non-negative rational arithmetic (`RatN`) with a proven-sound
       rational dual LP certifier for the cycle growth-budget LP:
         k_j <= x_j,  x_{j+1} <= G * x_j,  x_0 <= X_0  =>  sum k_j <= geomSum G m * x_0.
    3. Concrete kernel-checked convergent and dual LP certificates for cut-ladder bounds.
-/

import CollatzCycle.Basic

namespace CollatzCycle

/-! ### 1. Verified Binary Exponentiation & Exact Convergent Certifier (No `native_decide`) -/

/--
  Structurally recursive binary exponentiation in Nat (reduces directly in the
  Lean 4 kernel via `decide` with ZERO `native_decide` and ZERO well-founded
  recursion overhead).
-/
def fastPowAux : Nat -> Nat -> Nat -> Nat
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | fuel + 1, a, n =>
    let half := fastPowAux fuel a (n / 2)
    if n % 2 = 0 then half * half else a * (half * half)

theorem fastPowAux_eq_pow (fuel a n : Nat) (h : n < 2 ^ fuel) :
    fastPowAux fuel a n = a ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by
      simp only [Nat.pow_zero] at h
      omega
    subst hn
    simp [fastPowAux]
  | succ f ih =>
    cases n with
    | zero =>
      simp [fastPowAux]
    | succ m =>
      simp only [fastPowAux]
      have hdiv : (m + 1) / 2 < 2 ^ f := by
        rw [Nat.pow_succ] at h
        omega
      rw [ih ((m + 1) / 2) hdiv]
      by_cases heven : (m + 1) % 2 = 0
      · simp only [heven, ↓reduceIte]
        rw [← Nat.pow_add]
        have hsum : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
        rw [hsum]
      · simp only [heven, ↓reduceIte]
        rw [← Nat.pow_add]
        have hsum : (m + 1) / 2 + (m + 1) / 2 = m := by omega
        rw [hsum, Nat.pow_succ, Nat.mul_comm]

/-- Exact decidable predicate for upper convergent checks 2^S > 3^K via fastPowAux. -/
def checkTwoPowGtThreePow (fuel S K : Nat) : Bool :=
  decide (fastPowAux fuel 3 K < fastPowAux fuel 2 S)

theorem checkTwoPowGtThreePow_sound (fuel S K : Nat)
    (hS : S < 2 ^ fuel) (hK : K < 2 ^ fuel)
    (h : checkTwoPowGtThreePow fuel S K = true) : 2 ^ S > 3 ^ K := by
  unfold checkTwoPowGtThreePow at h
  have hlt : fastPowAux fuel 3 K < fastPowAux fuel 2 S := of_decide_eq_true h
  rw [fastPowAux_eq_pow fuel 3 K hK, fastPowAux_eq_pow fuel 2 S hS] at hlt
  exact hlt

/-- Exact decidable predicate for lower convergent checks 2^S < 3^K via fastPowAux. -/
def checkTwoPowLtThreePow (fuel S K : Nat) : Bool :=
  decide (fastPowAux fuel 2 S < fastPowAux fuel 3 K)

theorem checkTwoPowLtThreePow_sound (fuel S K : Nat)
    (hS : S < 2 ^ fuel) (hK : K < 2 ^ fuel)
    (h : checkTwoPowLtThreePow fuel S K = true) : 2 ^ S < 3 ^ K := by
  unfold checkTwoPowLtThreePow at h
  have hlt : fastPowAux fuel 2 S < fastPowAux fuel 3 K := of_decide_eq_true h
  rw [fastPowAux_eq_pow fuel 2 S hS, fastPowAux_eq_pow fuel 3 K hK] at hlt
  exact hlt

/-- Exact convergent bracket: 2^S_lo < 3^K < 2^S_hi, certifying S_hi = ceil(K * log_2 3). -/
def checkExactBracket (fuel S_lo S_hi K : Nat) : Bool :=
  decide (fastPowAux fuel 2 S_lo < fastPowAux fuel 3 K ∧ fastPowAux fuel 3 K < fastPowAux fuel 2 S_hi)

theorem checkExactBracket_sound (fuel S_lo S_hi K : Nat)
    (hSlo : S_lo < 2 ^ fuel) (hShi : S_hi < 2 ^ fuel) (hK : K < 2 ^ fuel)
    (h : checkExactBracket fuel S_lo S_hi K = true) :
    2 ^ S_lo < 3 ^ K ∧ 3 ^ K < 2 ^ S_hi := by
  unfold checkExactBracket at h
  have hb := of_decide_eq_true h
  rw [fastPowAux_eq_pow fuel 2 S_lo hSlo,
      fastPowAux_eq_pow fuel 3 K hK,
      fastPowAux_eq_pow fuel 2 S_hi hShi] at hb
  exact hb

-- Kernel-checked exact convergents of log_2(3) up to q_11 = 306 (pure `decide`, ZERO `native_decide`!):
theorem conv_q1_bracket   : 2 ^ 1 < 3 ^ 1 ∧ 3 ^ 1 < 2 ^ 2 :=
  checkExactBracket_sound 4 1 2 1 (by decide) (by decide) (by decide) (by decide)

theorem conv_q2_lower     : 2 ^ 3 < 3 ^ 2 :=
  checkTwoPowLtThreePow_sound 4 3 2 (by decide) (by decide) (by decide)

theorem conv_q3_bracket   : 2 ^ 4 < 3 ^ 3 ∧ 3 ^ 3 < 2 ^ 5 :=
  checkExactBracket_sound 4 4 5 3 (by decide) (by decide) (by decide) (by decide)

theorem conv_q5_bracket   : 2 ^ 7 < 3 ^ 5 ∧ 3 ^ 5 < 2 ^ 8 :=
  checkExactBracket_sound 4 7 8 5 (by decide) (by decide) (by decide) (by decide)

theorem conv_q12_bracket  : 2 ^ 19 < 3 ^ 12 ∧ 3 ^ 12 < 2 ^ 20 :=
  checkExactBracket_sound 6 19 20 12 (by decide) (by decide) (by decide) (by decide)

theorem conv_q17_bracket  : 2 ^ 26 < 3 ^ 17 ∧ 3 ^ 17 < 2 ^ 27 :=
  checkExactBracket_sound 6 26 27 17 (by decide) (by decide) (by decide) (by decide)

theorem conv_q29_bracket  : 2 ^ 45 < 3 ^ 29 ∧ 3 ^ 29 < 2 ^ 46 :=
  checkExactBracket_sound 7 45 46 29 (by decide) (by decide) (by decide) (by decide)

theorem conv_q41_bracket  : 2 ^ 64 < 3 ^ 41 ∧ 3 ^ 41 < 2 ^ 65 :=
  checkExactBracket_sound 8 64 65 41 (by decide) (by decide) (by decide) (by decide)

theorem conv_q53_bracket  : 2 ^ 84 < 3 ^ 53 ∧ 3 ^ 53 < 2 ^ 85 :=
  checkExactBracket_sound 8 84 85 53 (by decide) (by decide) (by decide) (by decide)

theorem conv_q306_bracket : 2 ^ 484 < 3 ^ 306 ∧ 3 ^ 306 < 2 ^ 485 :=
  checkExactBracket_sound 10 484 485 306 (by decide) (by decide) (by decide) (by decide)

/-! ### 2. Exact Non-Negative Rational Arithmetic (`RatN`) for Pure-Init LP Dual Certificates -/

/-- Exact non-negative rational number `num / den` with `den > 0`, pure Init! -/
structure RatN where
  num : Nat
  den : Nat
  hden : den > 0

namespace RatN

def ofNat (n : Nat) : RatN := ⟨n, 1, by decide⟩

def add (a b : RatN) : RatN :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def mul (a b : RatN) : RatN :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

/-- Exact inequality a <= b <=> a.num * b.den <= b.num * a.den. -/
def le (a b : RatN) : Prop :=
  a.num * b.den <= b.num * a.den

instance : LE RatN := ⟨RatN.le⟩

instance (a b : RatN) : Decidable (a <= b) :=
  inferInstanceAs (Decidable (a.num * b.den <= b.num * a.den))

theorem le_refl (a : RatN) : a <= a := Nat.le_refl _

theorem le_trans {a b c : RatN} (h1 : a <= b) (h2 : b <= c) : a <= c := by
  show a.num * c.den <= c.num * a.den
  have h1' : a.num * b.den <= b.num * a.den := h1
  have h2' : b.num * c.den <= c.num * b.den := h2
  have hmul1 : a.num * b.den * c.den <= b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den h1'
  have hmul2 : b.num * c.den * a.den <= c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den h2'
  have heq_mid : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
  have hcomb : a.num * c.den * b.den <= c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ <= b.num * a.den * c.den := hmul1
      _ = b.num * c.den * a.den := heq_mid
      _ <= c.num * b.den * a.den := hmul2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hcomb b.hden

theorem add_le_add {a b c d : RatN} (h1 : a <= b) (h2 : c <= d) :
    add a c <= add b d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) <=
       (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have h1' : a.num * b.den <= b.num * a.den := h1
  have h2' : c.num * d.den <= d.num * c.den := h2
  have t1 : a.num * c.den * (b.den * d.den) <= b.num * d.den * (a.den * c.den) := by
    have hm := Nat.mul_le_mul_right (c.den * d.den) h1'
    calc
      a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by ac_rfl
      _ <= b.num * a.den * (c.den * d.den) := hm
      _ = b.num * d.den * (a.den * c.den) := by ac_rfl
  have t2 : c.num * a.den * (b.den * d.den) <= d.num * b.den * (a.den * c.den) := by
    have hm := Nat.mul_le_mul_right (a.den * b.den) h2'
    calc
      c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by ac_rfl
      _ <= d.num * c.den * (a.den * b.den) := hm
      _ = d.num * b.den * (a.den * c.den) := by ac_rfl
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add t1 t2

theorem mul_le_mul_left (c : RatN) {a b : RatN} (h : a <= b) :
    mul c a <= mul c b := by
  show c.num * a.num * (c.den * b.den) <= c.num * b.num * (c.den * a.den)
  have h' : a.num * b.den <= b.num * a.den := h
  have hm := Nat.mul_le_mul_left (c.num * c.den) h'
  calc
    c.num * a.num * (c.den * b.den) = c.num * c.den * (a.num * b.den) := by ac_rfl
    _ <= c.num * c.den * (b.num * a.den) := hm
    _ = c.num * b.num * (c.den * a.den) := by ac_rfl

theorem add_one_mul_le (a b : RatN) :
    add b (mul a b) <= mul (add (ofNat 1) a) b := by
  show (b.num * (a.den * b.den) + a.num * b.num * b.den) * (1 * a.den * b.den) <=
       (1 * a.den + a.num * 1) * b.num * (b.den * (a.den * b.den))
  have hl : (b.num * (a.den * b.den) + a.num * b.num * b.den) * (1 * a.den * b.den) =
      (1 * a.den + a.num * 1) * b.num * (b.den * (a.den * b.den)) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    simp only [Nat.one_mul, Nat.mul_one]
    congr 1 <;> ac_rfl
  rw [hl]
  exact Nat.le_refl _

end RatN

/-- Sum of a list of RatN values. -/
def sumRatN : List RatN -> RatN
  | [] => RatN.ofNat 0
  | x :: xs => RatN.add x (sumRatN xs)

/--
  Exact geometric-series dual coefficient C_G(m) = 1 + G + G^2 + ... + G^(m-1)
  computed in exact RatN:
    geomSum G 0 = 0
    geomSum G (m + 1) = 1 + G * geomSum G m.
-/
def geomSum (G : RatN) : Nat -> RatN
  | 0 => RatN.ofNat 0
  | m + 1 => RatN.add (RatN.ofNat 1) (RatN.mul G (geomSum G m))

/--
  Growth-budget chain invariant in exact RatN:
    k_j <= x_j,  x_{j+1} <= G * x_j.
-/
inductive GrowthChain (G : RatN) : List RatN -> List RatN -> RatN -> Prop where
  | nil (x0 : RatN) : GrowthChain G [] [] x0
  | cons {k x xNext : RatN} {ks xs : List RatN}
      (hk : k <= x)
      (hstep : xNext <= RatN.mul G x)
      (hrest : GrowthChain G ks xs xNext) :
      GrowthChain G (k :: ks) (x :: xs) x

/--
  Theorem (e): Proven-sound Exact Rational Dual LP Growth-Budget Theorem!
  For ANY growth base G : RatN and ANY chain satisfying k_j <= x_j and x_{j+1} <= G * x_j,
    sum_{j=0}^{m-1} k_j <= geomSum G m * x_0 !
  Completely avoids Hercher-style convexity heuristics; proved by exact algebraic induction!
-/
theorem growthChain_dual_lp_bound {G x0 : RatN} {ks xs : List RatN}
    (hc : GrowthChain G ks xs x0) :
    sumRatN ks <= RatN.mul (geomSum G ks.length) x0 := by
  induction hc with
  | nil x =>
    show RatN.ofNat 0 <= RatN.mul (RatN.ofNat 0) x
    show 0 * (1 * x.den) <= 0 * x.num * 1
    simp
  | @cons k x xNext ks xs hk hstep hrest ih =>
    simp only [sumRatN, List.length_cons, geomSum]
    have h1 : sumRatN ks <= RatN.mul (geomSum G ks.length) (RatN.mul G x) :=
      RatN.le_trans ih (RatN.mul_le_mul_left (geomSum G ks.length) hstep)
    have hassoc : RatN.mul (geomSum G ks.length) (RatN.mul G x) <=
        RatN.mul (RatN.mul G (geomSum G ks.length)) x := by
      show (geomSum G ks.length).num * (G.num * x.num) * (G.den * (geomSum G ks.length).den * x.den) <=
           G.num * (geomSum G ks.length).num * x.num * ((geomSum G ks.length).den * (G.den * x.den))
      have heq : (geomSum G ks.length).num * (G.num * x.num) * (G.den * (geomSum G ks.length).den * x.den) =
          G.num * (geomSum G ks.length).num * x.num * ((geomSum G ks.length).den * (G.den * x.den)) := by
        ac_rfl
      rw [heq]
      exact Nat.le_refl _
    have h2 : sumRatN ks <= RatN.mul (RatN.mul G (geomSum G ks.length)) x :=
      RatN.le_trans h1 hassoc
    have hsum : RatN.add k (sumRatN ks) <=
        RatN.add x (RatN.mul (RatN.mul G (geomSum G ks.length)) x) :=
      RatN.add_le_add hk h2
    exact RatN.le_trans hsum (RatN.add_one_mul_le (RatN.mul G (geomSum G ks.length)) x)

/-- Concrete kernel-checked dual LP bound instance: for G = 317/200 (= 1.585) and m = 5,
    geomSum G 5 <= 16 (verified by pure kernel `decide`, ZERO `native_decide`!). -/
theorem dual_lp_G1585_m5_le_16 :
    geomSum ⟨317, 200, by decide⟩ 5 <= RatN.ofNat 16 := by
  decide

/-- Concrete kernel-checked dual LP bound instance: for G = 32/25 (= 1.28) and m = 10,
    geomSum G 10 <= 39 (verified by pure kernel `decide`, ZERO `native_decide`!). -/
theorem dual_lp_G128_m10_le_39 :
    geomSum ⟨32, 25, by decide⟩ 10 <= RatN.ofNat 39 := by
  decide

end CollatzCycle
