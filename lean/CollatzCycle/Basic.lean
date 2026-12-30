/-
  CollatzCycle/Basic.lean
  Pure Init-only Lean 4.37.1 formalization of the exact odd-to-odd Syracuse
  cycle equation in Nat (zero Mathlib, zero sorry, zero native_decide).
-/

namespace CollatzCycle

/-- Sum of a list of natural numbers (total exponent S = sum a_i). -/
def sumNat : List Nat -> Nat
  | [] => 0
  | a :: rest => a + sumNat rest

/-- Product of a list of natural numbers. -/
def prodNat : List Nat -> Nat
  | [] => 1
  | a :: rest => a * prodNat rest

theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp [sumNat, ih, Nat.add_assoc]

theorem prodNat_append (xs ys : List Nat) :
    prodNat (xs ++ ys) = prodNat xs * prodNat ys := by
  induction xs with
  | nil => simp [prodNat]
  | cons x xs ih =>
    simp [prodNat, ih, Nat.mul_assoc]

theorem prodNat_pos {xs : List Nat} (h : forall x, x ∈ xs -> x > 0) :
    prodNat xs > 0 := by
  induction xs with
  | nil => simp [prodNat]
  | cons x xs ih =>
    have hx : x > 0 := h x (List.Mem.head _)
    have hxs : prodNat xs > 0 := ih (fun y hy => h y (List.Mem.tail _ hy))
    simp only [prodNat]
    exact Nat.mul_pos hx hxs

/--
  Generalized Syracuse chain for the affine map x -> (q * x + d) / 2^a
  without subtraction underflow:
    q * x_i + d = 2^(a_i) * x_{i+1}.
-/
inductive SyracuseChain (q d : Nat) : Nat -> List Nat -> Nat -> Prop where
  | nil (x : Nat) : SyracuseChain q d x [] x
  | cons {x xNext xEnd a : Nat} {rest : List Nat}
      (hstep : q * x + d = 2 ^ a * xNext)
      (hrest : SyracuseChain q d xNext rest xEnd) :
      SyracuseChain q d x (a :: rest) xEnd

/--
  Exact cycle numerator constant C(exps) for generalized q*x + d Syracuse map:
    C([]) = 0
    C(a :: rest) = d * q^(rest.length) + 2^a * C(rest).
  Check: for a single step [a], C([a]) = d.
  For two steps [a0, a1], C([a0, a1]) = d * q + 2^a0 * d.
-/
def syracuseConst (q d : Nat) : List Nat -> Nat
  | [] => 0
  | a :: rest => d * q ^ rest.length + 2 ^ a * syracuseConst q d rest

/--
  Exact affine chain identity in pure Nat (no subtraction!):
    xEnd * 2^(sum exps) = x0 * q^(exps.length) + syracuseConst q d exps.
-/
theorem syracuseChain_eq {q d x0 xEnd : Nat} {exps : List Nat}
    (h : SyracuseChain q d x0 exps xEnd) :
    xEnd * 2 ^ sumNat exps = x0 * q ^ exps.length + syracuseConst q d exps := by
  induction h with
  | nil x =>
    simp [sumNat, syracuseConst]
  | @cons x xNext xEnd a rest hstep hrest ih =>
    simp only [sumNat, List.length_cons, syracuseConst]
    calc
      xEnd * 2 ^ (a + sumNat rest)
          = xEnd * (2 ^ a * 2 ^ sumNat rest) := by rw [Nat.pow_add]
      _ = 2 ^ a * (xEnd * 2 ^ sumNat rest) := by
            rw [Nat.mul_left_comm]
      _ = 2 ^ a * (xNext * q ^ rest.length + syracuseConst q d rest) := by
            rw [ih]
      _ = (2 ^ a * xNext) * q ^ rest.length + 2 ^ a * syracuseConst q d rest := by
            rw [Nat.mul_add, Nat.mul_assoc]
      _ = (q * x + d) * q ^ rest.length + 2 ^ a * syracuseConst q d rest := by
            rw [← hstep]
      _ = (q * x) * q ^ rest.length + d * q ^ rest.length + 2 ^ a * syracuseConst q d rest := by
            rw [Nat.add_mul]
      _ = x * (q * q ^ rest.length) + (d * q ^ rest.length + 2 ^ a * syracuseConst q d rest) := by
            rw [Nat.add_assoc, Nat.mul_comm q x, Nat.mul_assoc]
      _ = x * q ^ (rest.length + 1) + (d * q ^ rest.length + 2 ^ a * syracuseConst q d rest) := by
            rw [Nat.pow_succ, Nat.mul_comm (q ^ rest.length) q]

/--
  Exact odd-to-odd 3n + 1 Syracuse cycle equation in pure Nat:
    n0 * 2^S = n0 * 3^K + C(exps).
-/
theorem collatz_syracuse_cycle_eq {n0 : Nat} {exps : List Nat}
    (hcyc : SyracuseChain 3 1 n0 exps n0) :
    n0 * 2 ^ sumNat exps = n0 * 3 ^ exps.length + syracuseConst 3 1 exps :=
  syracuseChain_eq hcyc

/--
  Positivity of syracuseConst when d >= 1 and exps is nonempty.
-/
theorem syracuseConst_pos {q d a : Nat} {rest : List Nat}
    (hq : q > 0) (hd : d > 0) :
    syracuseConst q d (a :: rest) > 0 := by
  simp only [syracuseConst]
  have hp : q ^ rest.length > 0 := Nat.pow_pos hq
  have h1 : d * q ^ rest.length > 0 := Nat.mul_pos hd hp
  omega

/--
  Strict exponential inequality 2^S > 3^K for any positive nonempty 3n + 1 cycle.
-/
theorem collatz_syracuse_two_pow_gt_three_pow {n0 a : Nat} {rest : List Nat}
    (_hn0 : n0 > 0)
    (hcyc : SyracuseChain 3 1 n0 (a :: rest) n0) :
    2 ^ sumNat (a :: rest) > 3 ^ (a :: rest).length := by
  have heq := collatz_syracuse_cycle_eq hcyc
  have hcpos : syracuseConst 3 1 (a :: rest) > 0 :=
    syracuseConst_pos (by decide) (by decide)
  have hlt : n0 * 3 ^ (a :: rest).length < n0 * 2 ^ sumNat (a :: rest) := by
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Exact witness check: trivial 3n+1 cycle n0 = 1, exps = [2]. -/
theorem witness_3n1_trivial : SyracuseChain 3 1 1 [2] 1 :=
  SyracuseChain.cons (by decide) (SyracuseChain.nil 1)

/-- Exact witness check: 5n+1 cycle {13, 33, 83}, exps = [1, 1, 5]. -/
theorem witness_5n1_13 : SyracuseChain 5 1 13 [1, 1, 5] 13 :=
  SyracuseChain.cons (xNext := 33) (by decide)
    (SyracuseChain.cons (xNext := 83) (by decide)
      (SyracuseChain.cons (xNext := 13) (by decide) (SyracuseChain.nil 13)))

end CollatzCycle
