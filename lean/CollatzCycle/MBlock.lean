/-
  CollatzCycle/MBlock.lean
  Pure Init-only Lean 4.37.1 formalization of:
    1. Exact m-cycle block algebra and inter-block Diophantine identity in Nat:
         c_{j+1} * 2^(k_{j+1} + l_j) + 1 = c_j * 3^(k_j) + 2^(l_j)
    2. Exact Simons-de Weger m-cycle product identity in pure Nat:
         2^(K + L) * (prod t_j) * (prod (s_j + 1)) = 3^K * (prod (t_j + 1)) * (prod s_j)
    3. Strict inequality 2^(K + L) > 3^K for any positive m-cycle
    4. Exact global minimum bound k_0 >= 2 for nontrivial cycles (t_0 >= 2, t_0 <= t_1)
    5. Exact 2-adic parity lemma: c_j = 1 and k_j odd => l_j = 1 and k_{j+1} = 1.
-/

import CollatzCycle.Basic

namespace CollatzCycle

/-- A single ascending-then-descending block of a Collatz m-cycle. -/
structure MBlock where
  t : Nat
  s : Nat
  c : Nat
  k : Nat
  l : Nat
  deriving Repr, DecidableEq

/-- Local validity of a single block transitioning into next local minimum `tNext`. -/
structure ValidBlock (b : MBlock) (tNext : Nat) : Prop where
  ht_pos : b.t >= 1
  hc_pos : b.c >= 1
  hk_pos : b.k >= 1
  hl_pos : b.l >= 1
  ht_eq : b.t + 1 = b.c * 2 ^ b.k
  hs_eq : b.s + 1 = b.c * 3 ^ b.k
  hdrop : b.s = 2 ^ b.l * tNext

/--
  Theorem (b): Exact inter-block Diophantine identity in pure Nat (zero subtraction!):
    bNext.c * 2^(bNext.k + b.l) + 1 = b.c * 3^(b.k) + 2^(b.l).
-/
theorem interblock_diophantine_identity
    {b bNext : MBlock} {tAfter : Nat}
    (hb : ValidBlock b bNext.t)
    (hnext : ValidBlock bNext tAfter) :
    bNext.c * 2 ^ (bNext.k + b.l) + 1 = b.c * 3 ^ b.k + 2 ^ b.l := by
  calc
    bNext.c * 2 ^ (bNext.k + b.l) + 1
        = bNext.c * (2 ^ bNext.k * 2 ^ b.l) + 1 := by rw [Nat.pow_add]
    _ = (bNext.c * 2 ^ bNext.k) * 2 ^ b.l + 1 := by rw [Nat.mul_assoc]
    _ = (bNext.t + 1) * 2 ^ b.l + 1 := by rw [← hnext.ht_eq]
    _ = bNext.t * 2 ^ b.l + 2 ^ b.l + 1 := by rw [Nat.add_mul, Nat.one_mul]
    _ = 2 ^ b.l * bNext.t + 1 + 2 ^ b.l := by
          rw [Nat.mul_comm bNext.t (2 ^ b.l)]
          omega
    _ = b.s + 1 + 2 ^ b.l := by rw [← hb.hdrop]
    _ = b.c * 3 ^ b.k + 2 ^ b.l := by rw [hb.hs_eq]

/--
  Single-block scaling identity in pure Nat:
    2^(b.k) * (b.s + 1) = 3^(b.k) * (b.t + 1).
-/
theorem block_rise_identity {b : MBlock} {tNext : Nat} (hb : ValidBlock b tNext) :
    2 ^ b.k * (b.s + 1) = 3 ^ b.k * (b.t + 1) := by
  rw [hb.hs_eq, hb.ht_eq]
  calc
    2 ^ b.k * (b.c * 3 ^ b.k) = b.c * (2 ^ b.k * 3 ^ b.k) := by rw [Nat.mul_left_comm]
    _ = b.c * (3 ^ b.k * 2 ^ b.k) := by rw [Nat.mul_comm (2 ^ b.k) (3 ^ b.k)]
    _ = 3 ^ b.k * (b.c * 2 ^ b.k) := by rw [Nat.mul_left_comm]

/-- Helper: strict inequality 3^k > 2^k for k >= 1. -/
theorem three_pow_gt_two_pow {k : Nat} (hk : k >= 1) : 3 ^ k > 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hprev : 3 ^ (m + 1) > 2 ^ (m + 1) := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

/-- Every valid block strictly rises: b.s > b.t. -/
theorem block_peak_gt_min {b : MBlock} {tNext : Nat} (hb : ValidBlock b tNext) :
    b.s > b.t := by
  have hpow : 3 ^ b.k > 2 ^ b.k := three_pow_gt_two_pow hb.hk_pos
  have hmul : b.c * 3 ^ b.k > b.c * 2 ^ b.k := Nat.mul_lt_mul_of_pos_left hpow hb.hc_pos
  have h1 := hb.ht_eq
  have h2 := hb.hs_eq
  omega

/--
  Theorem (d): Exact global minimum bound k_0 >= 2!
  In any nontrivial cycle where t_0 >= 2 and t_0 <= t_1, the ascending run length
  from t_0 satisfies k_0 >= 2 (if k_0 = 1, then 4 * t_1 <= 3 * t_0 + 1, forcing t_0 <= 1).
-/
theorem global_min_k_ge_two {b0 : MBlock} {t1 : Nat}
    (hb0 : ValidBlock b0 t1)
    (ht0_nontriv : b0.t >= 2)
    (hmin : b0.t <= t1) :
    b0.k >= 2 := by
  have hk_pos := hb0.hk_pos
  by_cases h1 : b0.k = 1
  · exfalso
    have hrise := block_rise_identity hb0
    rw [h1] at hrise
    have h2s : 2 * b0.s = 3 * b0.t + 1 := by
      simp only [Nat.pow_one] at hrise
      omega
    have hpowl : 2 ^ b0.l >= 2 := by
      have hl := hb0.hl_pos
      cases hl_eq : b0.l with
      | zero => omega
      | succ m =>
        rw [Nat.pow_succ]
        have hp : 2 ^ m >= 1 := Nat.pow_pos (by decide)
        omega
    have hs_ge : b0.s >= 2 * t1 := by
      rw [hb0.hdrop]
      exact Nat.mul_le_mul_right t1 hpowl
    omega
  · omega

/--
  Chain of valid blocks linking `blocks` from its head to a target `tEnd`.
  For an m-cycle, `tEnd` equals the `t` of the first block!
-/
inductive BlockChain : List MBlock -> Nat -> Prop where
  | nil (tEnd : Nat) : BlockChain [] tEnd
  | single (b : MBlock) (tEnd : Nat) (hb : ValidBlock b tEnd) : BlockChain [b] tEnd
  | cons (b1 b2 : MBlock) (rest : List MBlock) (tEnd : Nat)
      (hb1 : ValidBlock b1 b2.t)
      (hrest : BlockChain (b2 :: rest) tEnd) :
      BlockChain (b1 :: b2 :: rest) tEnd

/-- Total odd steps K = sum k_j across blocks. -/
def totalK (bs : List MBlock) : Nat := sumNat (bs.map (·.k))

/-- Total halving steps L = sum l_j across blocks. -/
def totalL (bs : List MBlock) : Nat := sumNat (bs.map (·.l))

/-- Product of local minima prod t_j. -/
def prodT (bs : List MBlock) : Nat := prodNat (bs.map (·.t))

/-- Product of (t_j + 1). -/
def prodT1 (bs : List MBlock) : Nat := prodNat (bs.map (fun b => b.t + 1))

/-- Product of peaks prod s_j. -/
def prodS (bs : List MBlock) : Nat := prodNat (bs.map (·.s))

/-- Product of (s_j + 1). -/
def prodS1 (bs : List MBlock) : Nat := prodNat (bs.map (fun b => b.s + 1))

/-- Rise product identity over any BlockChain: 2^K * prod (s_j + 1) = 3^K * prod (t_j + 1). -/
theorem blockChain_rise_prod {bs : List MBlock} {tEnd : Nat}
    (hc : BlockChain bs tEnd) :
    2 ^ totalK bs * prodS1 bs = 3 ^ totalK bs * prodT1 bs := by
  induction hc with
  | nil _ => simp [totalK, prodS1, prodT1, sumNat, prodNat]
  | single b tEnd hb =>
    simp only [totalK, prodS1, prodT1, List.map, sumNat, prodNat, Nat.add_zero, Nat.mul_one]
    exact block_rise_identity hb
  | cons b1 b2 rest tEnd hb1 hrest ih =>
    have h1 := block_rise_identity hb1
    change 2 ^ (b1.k + totalK (b2 :: rest)) * ((b1.s + 1) * prodS1 (b2 :: rest)) =
           3 ^ (b1.k + totalK (b2 :: rest)) * ((b1.t + 1) * prodT1 (b2 :: rest))
    rw [Nat.pow_add, Nat.pow_add]
    calc
      2 ^ b1.k * 2 ^ totalK (b2 :: rest) * ((b1.s + 1) * prodS1 (b2 :: rest))
          = (2 ^ b1.k * (b1.s + 1)) * (2 ^ totalK (b2 :: rest) * prodS1 (b2 :: rest)) := by ac_rfl
      _ = (3 ^ b1.k * (b1.t + 1)) * (3 ^ totalK (b2 :: rest) * prodT1 (b2 :: rest)) := by rw [h1, ih]
      _ = 3 ^ b1.k * 3 ^ totalK (b2 :: rest) * ((b1.t + 1) * prodT1 (b2 :: rest)) := by ac_rfl

/-- Drop product identity over any nonempty BlockChain ending at `tEnd`:
    head.t * prodS (head :: rest) = 2^(totalL (head :: rest)) * prodT (head :: rest) * tEnd.
    When `tEnd = head.t` (cyclic closure!), canceling `head.t > 0` yields `prodS = 2^L * prodT`!
-/
theorem blockChain_drop_prod_aux {b0 : MBlock} {rest : List MBlock} {tEnd : Nat}
    (hc : BlockChain (b0 :: rest) tEnd) :
    b0.t * prodS (b0 :: rest) = 2 ^ totalL (b0 :: rest) * prodT (b0 :: rest) * tEnd := by
  induction rest generalizing b0 with
  | nil =>
    cases hc with
    | single _ _ hb =>
      simp only [prodS, totalL, prodT, List.map, sumNat, prodNat, Nat.add_zero, Nat.mul_one]
      rw [hb.hdrop]
      ac_rfl
  | cons b1 tail ih =>
    cases hc with
    | cons _ _ _ _ hb0 hrest =>
      have hsub := ih hrest
      simp only [prodS, totalL, prodT, List.map, sumNat, prodNat] at hsub ⊢
      rw [Nat.pow_add, hb0.hdrop]
      calc
        b0.t * (2 ^ b0.l * b1.t * (b1.s * prodNat (List.map (·.s) tail)))
            = b0.t * 2 ^ b0.l * (b1.t * (b1.s * prodNat (List.map (·.s) tail))) := by ac_rfl
        _ = b0.t * 2 ^ b0.l *
              (2 ^ (b1.l + sumNat (List.map (·.l) tail)) *
                (b1.t * prodNat (List.map (·.t) tail)) * tEnd) := by
              rw [hsub]
        _ = 2 ^ b0.l * 2 ^ (b1.l + sumNat (List.map (·.l) tail)) *
              (b0.t * (b1.t * prodNat (List.map (·.t) tail))) * tEnd := by
              ac_rfl

/-- Cyclic drop product identity: for any closed m-cycle starting at `b0`, prodS = 2^L * prodT. -/
theorem mcycle_drop_prod {b0 : MBlock} {rest : List MBlock}
    (hcyc : BlockChain (b0 :: rest) b0.t) :
    prodS (b0 :: rest) = 2 ^ totalL (b0 :: rest) * prodT (b0 :: rest) := by
  have haux := blockChain_drop_prod_aux hcyc
  have ht0_pos : b0.t > 0 := by
    cases hcyc with
    | single _ _ hb => exact hb.ht_pos
    | cons _ _ _ _ hb _ => exact hb.ht_pos
  have hrew : b0.t * prodS (b0 :: rest) = b0.t * (2 ^ totalL (b0 :: rest) * prodT (b0 :: rest)) := by
    rw [haux]
    ac_rfl
  exact Nat.eq_of_mul_eq_mul_left ht0_pos hrew

/--
  Theorem (c): Exact Simons-de Weger m-cycle product identity in pure Nat!
    2^(K + L) * (prod t_j) * (prod (s_j + 1)) = 3^K * (prod (t_j + 1)) * (prod s_j).
-/
theorem simons_de_weger_product_identity {b0 : MBlock} {rest : List MBlock}
    (hcyc : BlockChain (b0 :: rest) b0.t) :
    2 ^ (totalK (b0 :: rest) + totalL (b0 :: rest)) * prodT (b0 :: rest) * prodS1 (b0 :: rest) =
      3 ^ totalK (b0 :: rest) * prodT1 (b0 :: rest) * prodS (b0 :: rest) := by
  have hrise := blockChain_rise_prod hcyc
  have hdrop := mcycle_drop_prod hcyc
  rw [Nat.pow_add, hdrop]
  calc
    2 ^ totalK (b0 :: rest) * 2 ^ totalL (b0 :: rest) * prodT (b0 :: rest) * prodS1 (b0 :: rest)
        = (2 ^ totalK (b0 :: rest) * prodS1 (b0 :: rest)) *
          (2 ^ totalL (b0 :: rest) * prodT (b0 :: rest)) := by ac_rfl
    _ = (3 ^ totalK (b0 :: rest) * prodT1 (b0 :: rest)) *
          (2 ^ totalL (b0 :: rest) * prodT (b0 :: rest)) := by rw [hrise]
    _ = 3 ^ totalK (b0 :: rest) * prodT1 (b0 :: rest) *
          (2 ^ totalL (b0 :: rest) * prodT (b0 :: rest)) := by ac_rfl

/-- Positivity of prodT * prodS1 over any BlockChain. -/
theorem blockChain_prodT_prodS1_pos {bs : List MBlock} {tEnd : Nat}
    (hc : BlockChain bs tEnd) :
    prodT bs * prodS1 bs > 0 := by
  induction hc with
  | nil _ => simp [prodT, prodS1, prodNat]
  | single bx _ hbx =>
    simp only [prodT, prodS1, List.map, prodNat, Nat.mul_one]
    exact Nat.mul_pos hbx.ht_pos (Nat.succ_pos _)
  | cons bx by_ br _ hbx _ ihx =>
    change (bx.t * prodT (by_ :: br)) * ((bx.s + 1) * prodS1 (by_ :: br)) > 0
    have hm1 : bx.t * (bx.s + 1) > 0 := Nat.mul_pos hbx.ht_pos (Nat.succ_pos _)
    have heq : (bx.t * prodT (by_ :: br)) * ((bx.s + 1) * prodS1 (by_ :: br)) =
        (bx.t * (bx.s + 1)) * (prodT (by_ :: br) * prodS1 (by_ :: br)) := by ac_rfl
    rw [heq]
    exact Nat.mul_pos hm1 ihx

/-- Strict inequality: prodT * prodS1 < prodT1 * prodS for any nonempty BlockChain. -/
theorem blockChain_prod_strict_lt {b0 : MBlock} {rest : List MBlock} {tEnd : Nat}
    (hc : BlockChain (b0 :: rest) tEnd) :
    prodT (b0 :: rest) * prodS1 (b0 :: rest) < prodT1 (b0 :: rest) * prodS (b0 :: rest) := by
  induction rest generalizing b0 with
  | nil =>
    cases hc with
    | single _ _ hb =>
      simp only [prodT, prodS1, prodT1, prodS, List.map, prodNat, Nat.mul_one]
      have hgt : b0.s > b0.t := block_peak_gt_min hb
      calc
        b0.t * (b0.s + 1) = b0.t * b0.s + b0.t := by rw [Nat.mul_add, Nat.mul_one]
        _ < b0.t * b0.s + b0.s := Nat.add_lt_add_left hgt _
        _ = (b0.t + 1) * b0.s := by rw [Nat.add_mul, Nat.one_mul]
  | cons b1 tail ih =>
    cases hc with
    | cons _ _ _ _ hb0 hrest =>
      have hsub := ih hrest
      have hgt0 : b0.s > b0.t := block_peak_gt_min hb0
      have hstep : b0.t * (b0.s + 1) < (b0.t + 1) * b0.s := by
        calc
          b0.t * (b0.s + 1) = b0.t * b0.s + b0.t := by rw [Nat.mul_add, Nat.mul_one]
          _ < b0.t * b0.s + b0.s := Nat.add_lt_add_left hgt0 _
          _ = (b0.t + 1) * b0.s := by rw [Nat.add_mul, Nat.one_mul]
      have hpos1 : b0.t * (b0.s + 1) > 0 := Nat.mul_pos hb0.ht_pos (Nat.succ_pos _)
      have hpos2 : prodT (b1 :: tail) * prodS1 (b1 :: tail) > 0 :=
        blockChain_prodT_prodS1_pos hrest
      change (b0.t * prodT (b1 :: tail)) * ((b0.s + 1) * prodS1 (b1 :: tail)) <
             ((b0.t + 1) * prodT1 (b1 :: tail)) * (b0.s * prodS (b1 :: tail))
      have hlhs : (b0.t * prodT (b1 :: tail)) * ((b0.s + 1) * prodS1 (b1 :: tail)) =
          (b0.t * (b0.s + 1)) * (prodT (b1 :: tail) * prodS1 (b1 :: tail)) := by ac_rfl
      have hrhs : ((b0.t + 1) * prodT1 (b1 :: tail)) * (b0.s * prodS (b1 :: tail)) =
          ((b0.t + 1) * b0.s) * (prodT1 (b1 :: tail) * prodS (b1 :: tail)) := by ac_rfl
      rw [hlhs, hrhs]
      calc
        (b0.t * (b0.s + 1)) * (prodT (b1 :: tail) * prodS1 (b1 :: tail))
            < ((b0.t + 1) * b0.s) * (prodT (b1 :: tail) * prodS1 (b1 :: tail)) :=
              Nat.mul_lt_mul_of_pos_right hstep hpos2
        _ < ((b0.t + 1) * b0.s) * (prodT1 (b1 :: tail) * prodS (b1 :: tail)) :=
              Nat.mul_lt_mul_of_pos_left hsub (Nat.lt_trans hpos1 hstep)

/-- Corollary: Every closed positive m-cycle satisfies 2^(K + L) > 3^K. -/
theorem mcycle_two_pow_gt_three_pow {b0 : MBlock} {rest : List MBlock}
    (hcyc : BlockChain (b0 :: rest) b0.t) :
    2 ^ (totalK (b0 :: rest) + totalL (b0 :: rest)) > 3 ^ totalK (b0 :: rest) := by
  have hprod := simons_de_weger_product_identity hcyc
  have hlt := blockChain_prod_strict_lt hcyc
  have h3pos : 3 ^ totalK (b0 :: rest) > 0 := Nat.pow_pos (by decide)
  have hmul : 3 ^ totalK (b0 :: rest) * (prodT (b0 :: rest) * prodS1 (b0 :: rest)) <
      2 ^ (totalK (b0 :: rest) + totalL (b0 :: rest)) * (prodT (b0 :: rest) * prodS1 (b0 :: rest)) := by
    have hr : 2 ^ (totalK (b0 :: rest) + totalL (b0 :: rest)) * (prodT (b0 :: rest) * prodS1 (b0 :: rest)) =
        3 ^ totalK (b0 :: rest) * (prodT1 (b0 :: rest) * prodS (b0 :: rest)) := by
      calc
        2 ^ (totalK (b0 :: rest) + totalL (b0 :: rest)) * (prodT (b0 :: rest) * prodS1 (b0 :: rest))
            = 2 ^ (totalK (b0 :: rest) + totalL (b0 :: rest)) * prodT (b0 :: rest) * prodS1 (b0 :: rest) := by
              rw [Nat.mul_assoc]
        _ = 3 ^ totalK (b0 :: rest) * prodT1 (b0 :: rest) * prodS (b0 :: rest) := hprod
        _ = 3 ^ totalK (b0 :: rest) * (prodT1 (b0 :: rest) * prodS (b0 :: rest)) := by
              rw [Nat.mul_assoc]
    rw [hr]
    exact Nat.mul_lt_mul_of_pos_left hlt h3pos
  exact Nat.lt_of_mul_lt_mul_right hmul

/--
  Bonus 2-adic parity theorem (exact two-rise barrier for c_j = 1, k_j odd!):
  For every q : Nat, 3^(2 * q + 1) % 8 = 3.
-/
theorem three_pow_odd_mod_eight (q : Nat) : (3 ^ (2 * q + 1)) % 8 = 3 := by
  induction q with
  | zero => decide
  | succ n ih =>
    have hrew : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
    rw [hrew, Nat.pow_add, Nat.mul_mod, ih]

/--
  If a valid block has c = 1, odd k = 2*q + 1, and transitions into odd tNext
  with odd cNext, then l = 1 and kNext = 1 (forcing the next step to drop!).
-/
theorem c_one_odd_k_forces_l_one_and_knext_one
    {b bNext : MBlock} {tAfter : Nat} {q : Nat}
    (hb : ValidBlock b bNext.t)
    (hnext : ValidBlock bNext tAfter)
    (hc1 : b.c = 1)
    (hk_odd : b.k = 2 * q + 1) :
    b.l = 1 ∧ bNext.k = 1 := by
  have hmod8 : (3 ^ b.k) % 8 = 3 := by
    rw [hk_odd]
    exact three_pow_odd_mod_eight q
  have hs_eq : b.s + 1 = 3 ^ b.k := by
    have h := hb.hs_eq
    rw [hc1, Nat.one_mul] at h
    exact h
  have hs_mod8 : b.s % 8 = 2 := by omega
  have hl_eq_1 : b.l = 1 := by
    by_cases hl : b.l = 1
    · exact hl
    · exfalso
      have hl2 : b.l >= 2 := by
        have := hb.hl_pos
        omega
      have h4div : 4 ∣ 2 ^ b.l := by
        obtain ⟨m, hm⟩ : exists m, b.l = m + 2 := ⟨b.l - 2, by omega⟩
        rw [hm, Nat.pow_add]
        exact ⟨2 ^ m, by rw [Nat.mul_comm]⟩
      have h4s : 4 ∣ b.s := by
        rw [hb.hdrop]
        exact Nat.dvd_trans h4div (Nat.dvd_mul_right _ _)
      omega
  refine ⟨hl_eq_1, ?_⟩
  have hdioph := interblock_diophantine_identity hb hnext
  rw [hc1, Nat.one_mul, hl_eq_1] at hdioph
  -- bNext.c * 2^(bNext.k + 1) + 1 = 3^b.k + 2 => bNext.c * 2^(bNext.k + 1) % 8 = 4
  have hmod8_lhs : (bNext.c * 2 ^ (bNext.k + 1)) % 8 = 4 := by omega
  by_cases hkn : bNext.k = 1
  · exact hkn
  · exfalso
    have hkn2 : bNext.k >= 2 := by
      have := hnext.hk_pos
      omega
    have h8div : 8 ∣ 2 ^ (bNext.k + 1) := by
      obtain ⟨m, hm⟩ : exists m, bNext.k + 1 = m + 3 := ⟨bNext.k - 2, by omega⟩
      rw [hm, Nat.pow_add]
      exact ⟨2 ^ m, by rw [Nat.mul_comm]⟩
    have h8lhs : 8 ∣ bNext.c * 2 ^ (bNext.k + 1) :=
      Nat.dvd_trans h8div (Nat.dvd_mul_left _ _)
    omega

end CollatzCycle
