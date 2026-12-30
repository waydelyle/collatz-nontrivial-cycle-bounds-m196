/-
  CollatzCycle/PrefixRecurrence.lean
  Pure Init-only Lean 4.37.1 formalization (ZERO Mathlib, ZERO sorry,
  ZERO native_decide, standard axioms only!) of the exact algebraic foundation
  behind the C++20/GMP meet-in-the-middle and CRT prefix engines:

    1. Single-block reverse affine identity in pure Nat (zero subtraction underflow):
         3^(b.k) * (b.t + 1) + 2^(b.k + b.l) = 2^(b.k + b.l) * (tNext + 1) + 2^(b.k).
    2. Exact multi-rise telescoping reverse affine identity over any r-block chain
       bs = [b_0, ..., b_{r-1}] ending at t_r with cumulative odd counts K_i and
       cumulative falls L_i:
         3^(K_r) * (t_0 + 1) + negSum bs = 2^(K_r + L_r) * (t_r + 1) + posSum bs
       where:
         posSum bs = sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i)
         negSum bs = sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i + l_i)
       so in Int:
         3^(K_r) * (t_0 + 1) = 2^(K_r + L_r) * (t_r + 1)
                               + sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i) * (1 - 2^(l_i)).
    3. Exact equivalence between the recursive sums (posSum / negSum) and the
       explicit indexed prefix sums over i = 0..r-1 with cumulative K_i and L_i.
    4. Exact 2-adic modular congruence upgraded by a final rise k_last (where
       2^(k_last) | (t_r + 1)):
         (3^(K_r) * (t_0 + 1) + negSum bs) % 2^(K_r + k_last + L_r)
           = posSum bs % 2^(K_r + k_last + L_r).
    5. Exact sparse first-rise shortening theorem: starting b <= k_0 odd steps
       later multiplies (t_0 + 1) by (3/2)^b (i.e., 2^b * (t'_0 + 1) = 3^b * (t_0 + 1)),
       matches b consecutive Syracuse odd steps `SyracuseChain 3 1 t_0 (replicate b 1) t'_0`,
       preserves the peak s_0 and every fall l_i (and cumulative fall L_i),
       shifts every cumulative odd count K_i (i >= 1) down by exactly b,
       and yields the shortened reverse affine identity and 2-adic congruence!
-/

import CollatzCycle.Basic
import CollatzCycle.MBlock

namespace CollatzCycle

/-! ### 1. Exact Single-Block & Multi-Rise Reverse Affine Identities (Pure Nat) -/

/--
  Single-block reverse affine identity in pure Nat (zero subtraction!):
    3^(b.k) * (b.t + 1) + 2^(b.k + b.l) = 2^(b.k + b.l) * (tNext + 1) + 2^(b.k).
-/
theorem single_block_reverse_affine {b : MBlock} {tNext : Nat}
    (hb : ValidBlock b tNext) :
    3 ^ b.k * (b.t + 1) + 2 ^ (b.k + b.l) =
      2 ^ (b.k + b.l) * (tNext + 1) + 2 ^ b.k := by
  have hrise := block_rise_identity hb
  have hdrop := hb.hdrop
  rw [Nat.pow_add]
  calc
    3 ^ b.k * (b.t + 1) + 2 ^ b.k * 2 ^ b.l
        = 2 ^ b.k * (b.s + 1) + 2 ^ b.k * 2 ^ b.l := by rw [← hrise]
    _ = 2 ^ b.k * (2 ^ b.l * tNext + 1) + 2 ^ b.k * 2 ^ b.l := by rw [hdrop]
    _ = 2 ^ b.k * (2 ^ b.l * tNext + 1 + 2 ^ b.l) := by rw [← Nat.mul_add]
    _ = 2 ^ b.k * (2 ^ b.l * (tNext + 1) + 1) := by
          congr 1
          rw [Nat.mul_add, Nat.mul_one]
          omega
    _ = 2 ^ b.k * (2 ^ b.l * (tNext + 1)) + 2 ^ b.k * 1 := by rw [Nat.mul_add]
    _ = 2 ^ b.k * 2 ^ b.l * (tNext + 1) + 2 ^ b.k := by
          rw [Nat.mul_assoc, Nat.mul_one]

/-- Positive-side telescoping sum: sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i). -/
def prefixPosSum : List MBlock -> Nat
  | [] => 0
  | b :: rest => 3 ^ totalK rest * 2 ^ b.k + 2 ^ (b.k + b.l) * prefixPosSum rest

/-- Negative-side telescoping sum (moved to LHS in Nat):
    sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i + l_i). -/
def prefixNegSum : List MBlock -> Nat
  | [] => 0
  | b :: rest => 3 ^ totalK rest * 2 ^ (b.k + b.l) + 2 ^ (b.k + b.l) * prefixNegSum rest

/-- Starting minimum `t_0` of a block chain ending at `tEnd`. -/
def chainStart (bs : List MBlock) (tEnd : Nat) : Nat :=
  match bs with
  | [] => tEnd
  | b :: _ => b.t

/--
  EXACT MULTI-RISE TELESCOPING REVERSE AFFINE IDENTITY (PURE NAT, ZERO SUBTRACTION!):
  For ANY chain of r consecutive valid Collatz blocks `bs = [b_0, ..., b_{r-1}]`
  transitioning into `tEnd`, with total odd count K_r = totalK bs and total fall
  L_r = totalL bs:
    3^(K_r) * (t_0 + 1) + prefixNegSum bs = 2^(K_r + L_r) * (tEnd + 1) + prefixPosSum bs.
-/
theorem multi_rise_reverse_affine_nat {bs : List MBlock} {tEnd : Nat}
    (hc : BlockChain bs tEnd) :
    3 ^ totalK bs * (chainStart bs tEnd + 1) + prefixNegSum bs =
      2 ^ (totalK bs + totalL bs) * (tEnd + 1) + prefixPosSum bs := by
  induction hc with
  | nil t =>
    simp [totalK, totalL, sumNat, chainStart, prefixPosSum, prefixNegSum]
  | single b t hb =>
    simp only [totalK, totalL, List.map, sumNat, Nat.add_zero, chainStart,
               prefixPosSum, prefixNegSum, Nat.pow_zero, Nat.one_mul, Nat.mul_zero]
    exact single_block_reverse_affine hb
  | cons b1 b2 rest tEnd hb1 hrest ih =>
    have h1 := single_block_reverse_affine hb1
    change 3 ^ (b1.k + totalK (b2 :: rest)) * (b1.t + 1) +
           (3 ^ totalK (b2 :: rest) * 2 ^ (b1.k + b1.l) +
            2 ^ (b1.k + b1.l) * prefixNegSum (b2 :: rest)) =
           2 ^ ((b1.k + totalK (b2 :: rest)) + (b1.l + totalL (b2 :: rest))) * (tEnd + 1) +
           (3 ^ totalK (b2 :: rest) * 2 ^ b1.k +
            2 ^ (b1.k + b1.l) * prefixPosSum (b2 :: rest))
    have h1_scaled :
        3 ^ (b1.k + totalK (b2 :: rest)) * (b1.t + 1) +
        3 ^ totalK (b2 :: rest) * 2 ^ (b1.k + b1.l) =
        3 ^ totalK (b2 :: rest) * (2 ^ (b1.k + b1.l) * (b2.t + 1)) +
        3 ^ totalK (b2 :: rest) * 2 ^ b1.k := by
      calc
        3 ^ (b1.k + totalK (b2 :: rest)) * (b1.t + 1) +
          3 ^ totalK (b2 :: rest) * 2 ^ (b1.k + b1.l)
            = 3 ^ totalK (b2 :: rest) * (3 ^ b1.k * (b1.t + 1)) +
              3 ^ totalK (b2 :: rest) * 2 ^ (b1.k + b1.l) := by
                rw [Nat.pow_add]; congr 1; ac_rfl
        _ = 3 ^ totalK (b2 :: rest) * (3 ^ b1.k * (b1.t + 1) + 2 ^ (b1.k + b1.l)) := by
              rw [← Nat.mul_add]
        _ = 3 ^ totalK (b2 :: rest) * (2 ^ (b1.k + b1.l) * (b2.t + 1) + 2 ^ b1.k) := by
              rw [h1]
        _ = 3 ^ totalK (b2 :: rest) * (2 ^ (b1.k + b1.l) * (b2.t + 1)) +
            3 ^ totalK (b2 :: rest) * 2 ^ b1.k := by
              rw [Nat.mul_add]
    have hih_scaled :
        2 ^ (b1.k + b1.l) * (3 ^ totalK (b2 :: rest) * (b2.t + 1)) +
        2 ^ (b1.k + b1.l) * prefixNegSum (b2 :: rest) =
        2 ^ ((b1.k + totalK (b2 :: rest)) + (b1.l + totalL (b2 :: rest))) * (tEnd + 1) +
        2 ^ (b1.k + b1.l) * prefixPosSum (b2 :: rest) := by
      simp only [chainStart] at ih
      have hexp : (b1.k + totalK (b2 :: rest)) + (b1.l + totalL (b2 :: rest)) =
          (b1.k + b1.l) + (totalK (b2 :: rest) + totalL (b2 :: rest)) := by omega
      calc
        2 ^ (b1.k + b1.l) * (3 ^ totalK (b2 :: rest) * (b2.t + 1)) +
          2 ^ (b1.k + b1.l) * prefixNegSum (b2 :: rest)
            = 2 ^ (b1.k + b1.l) * (3 ^ totalK (b2 :: rest) * (b2.t + 1) + prefixNegSum (b2 :: rest)) := by
                rw [← Nat.mul_add]
        _ = 2 ^ (b1.k + b1.l) * (2 ^ (totalK (b2 :: rest) + totalL (b2 :: rest)) * (tEnd + 1) + prefixPosSum (b2 :: rest)) := by
              rw [ih]
        _ = 2 ^ (b1.k + b1.l) * (2 ^ (totalK (b2 :: rest) + totalL (b2 :: rest)) * (tEnd + 1)) +
            2 ^ (b1.k + b1.l) * prefixPosSum (b2 :: rest) := by
              rw [Nat.mul_add]
        _ = 2 ^ ((b1.k + totalK (b2 :: rest)) + (b1.l + totalL (b2 :: rest))) * (tEnd + 1) +
            2 ^ (b1.k + b1.l) * prefixPosSum (b2 :: rest) := by
              have hpow : 2 ^ ((b1.k + totalK (b2 :: rest)) + (b1.l + totalL (b2 :: rest))) =
                  2 ^ (b1.k + b1.l) * 2 ^ (totalK (b2 :: rest) + totalL (b2 :: rest)) := by
                rw [hexp, Nat.pow_add]
              rw [hpow, Nat.mul_assoc]
    have hswap :
        3 ^ totalK (b2 :: rest) * (2 ^ (b1.k + b1.l) * (b2.t + 1)) =
        2 ^ (b1.k + b1.l) * (3 ^ totalK (b2 :: rest) * (b2.t + 1)) := by ac_rfl
    omega

/-! ### 2. Exact Indexed Sum Equivalence (Cumulative K_i, L_i Representation) -/

/--
  Explicit indexed positive sum accumulating prefix (K_prev, L_prev) across blocks:
    sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i).
-/
def indexedPosSum (K_prev L_prev : Nat) : List MBlock -> Nat
  | [] => 0
  | b :: rest =>
      let K_next := K_prev + b.k
      let L_next := L_prev + b.l
      3 ^ totalK rest * 2 ^ (K_next + L_prev) + indexedPosSum K_next L_next rest

/--
  Explicit indexed negative sum accumulating prefix (K_prev, L_prev) across blocks:
    sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i + l_i).
-/
def indexedNegSum (K_prev L_prev : Nat) : List MBlock -> Nat
  | [] => 0
  | b :: rest =>
      let K_next := K_prev + b.k
      let L_next := L_prev + b.l
      3 ^ totalK rest * 2 ^ (K_next + L_next) + indexedNegSum K_next L_next rest

/--
  Explicit indexed signed Int alternating sum:
    sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i) * (1 - 2^(l_i)).
-/
def indexedAltSumInt (K_prev L_prev : Nat) : List MBlock -> Int
  | [] => 0
  | b :: rest =>
      let K_next := K_prev + b.k
      let L_next := L_prev + b.l
      ((3 ^ totalK rest : Nat) : Int) * ((2 ^ (K_next + L_prev) : Nat) : Int) *
        (1 - ((2 ^ b.l : Nat) : Int)) +
      indexedAltSumInt K_next L_next rest

theorem indexedPosSum_shift (K_prev L_prev : Nat) (bs : List MBlock) :
    indexedPosSum K_prev L_prev bs = 2 ^ (K_prev + L_prev) * prefixPosSum bs := by
  induction bs generalizing K_prev L_prev with
  | nil => simp [indexedPosSum, prefixPosSum]
  | cons b rest ih =>
    simp only [indexedPosSum, prefixPosSum]
    rw [ih (K_prev + b.k) (L_prev + b.l), Nat.mul_add]
    congr 1
    · have hexp : K_prev + b.k + L_prev = (K_prev + L_prev) + b.k := by omega
      rw [hexp, Nat.pow_add]
      ac_rfl
    · have hexp : K_prev + b.k + (L_prev + b.l) = (K_prev + L_prev) + (b.k + b.l) := by omega
      rw [hexp, Nat.pow_add, Nat.mul_assoc]

theorem indexedNegSum_shift (K_prev L_prev : Nat) (bs : List MBlock) :
    indexedNegSum K_prev L_prev bs = 2 ^ (K_prev + L_prev) * prefixNegSum bs := by
  induction bs generalizing K_prev L_prev with
  | nil => simp [indexedNegSum, prefixNegSum]
  | cons b rest ih =>
    simp only [indexedNegSum, prefixNegSum]
    rw [ih (K_prev + b.k) (L_prev + b.l), Nat.mul_add]
    congr 1
    · have hexp : K_prev + b.k + (L_prev + b.l) = (K_prev + L_prev) + (b.k + b.l) := by omega
      rw [hexp, Nat.pow_add]
      ac_rfl
    · have hexp : K_prev + b.k + (L_prev + b.l) = (K_prev + L_prev) + (b.k + b.l) := by omega
      rw [hexp, Nat.pow_add, Nat.mul_assoc]

theorem indexedPosSum_zero_eq (bs : List MBlock) :
    indexedPosSum 0 0 bs = prefixPosSum bs := by
  rw [indexedPosSum_shift, Nat.add_zero, Nat.pow_zero, Nat.one_mul]

theorem indexedNegSum_zero_eq (bs : List MBlock) :
    indexedNegSum 0 0 bs = prefixNegSum bs := by
  rw [indexedNegSum_shift, Nat.add_zero, Nat.pow_zero, Nat.one_mul]

theorem indexedAltSumInt_eq_diff (K_prev L_prev : Nat) (bs : List MBlock) :
    indexedAltSumInt K_prev L_prev bs =
      (indexedPosSum K_prev L_prev bs : Int) - (indexedNegSum K_prev L_prev bs : Int) := by
  induction bs generalizing K_prev L_prev with
  | nil => simp [indexedAltSumInt, indexedPosSum, indexedNegSum]
  | cons b rest ih =>
    simp only [indexedAltSumInt, indexedPosSum, indexedNegSum]
    rw [ih (K_prev + b.k) (L_prev + b.l)]
    have hexp : K_prev + b.k + (L_prev + b.l) = (K_prev + b.k + L_prev) + b.l := by omega
    have hpow : 2 ^ (K_prev + b.k + (L_prev + b.l)) = 2 ^ (K_prev + b.k + L_prev) * 2 ^ b.l := by
      rw [hexp, Nat.pow_add]
    rw [hpow]
    have hterm :
        ((3 ^ totalK rest : Nat) : Int) * ((2 ^ (K_prev + b.k + L_prev) : Nat) : Int) *
          (1 - ((2 ^ b.l : Nat) : Int)) =
        (((3 ^ totalK rest * 2 ^ (K_prev + b.k + L_prev) : Nat) : Int)) -
        (((3 ^ totalK rest * (2 ^ (K_prev + b.k + L_prev) * 2 ^ b.l) : Nat) : Int)) := by
      rw [Int.mul_sub, Int.mul_one]
      simp only [Int.natCast_mul]
      rw [Int.mul_assoc]
    rw [hterm]
    simp only [Int.natCast_add]
    omega

/--
  EXACT SIGNED INT MULTI-RISE REVERSE AFFINE IDENTITY:
    3^(K_r) * (t_0 + 1)
      = 2^(K_r + L_r) * (t_r + 1)
        + sum_{i=0}^{r-1} 3^(K_r - K_{i+1}) * 2^(K_{i+1} + L_i) * (1 - 2^(l_i)).
-/
theorem multi_rise_reverse_affine_int {bs : List MBlock} {tEnd : Nat}
    (hc : BlockChain bs tEnd) :
    ((3 ^ totalK bs : Nat) : Int) * ((chainStart bs tEnd + 1 : Nat) : Int) =
      ((2 ^ (totalK bs + totalL bs) : Nat) : Int) * ((tEnd + 1 : Nat) : Int) +
      indexedAltSumInt 0 0 bs := by
  have hnat := multi_rise_reverse_affine_nat hc
  rw [indexedAltSumInt_eq_diff, indexedPosSum_zero_eq, indexedNegSum_zero_eq]
  have hint :
      ((3 ^ totalK bs * (chainStart bs tEnd + 1) + prefixNegSum bs : Nat) : Int) =
      ((2 ^ (totalK bs + totalL bs) * (tEnd + 1) + prefixPosSum bs : Nat) : Int) :=
    congrArg Int.ofNat hnat
  simp only [Int.natCast_add, Int.natCast_mul] at hint
  omega

/-! ### 3. Exact 2-Adic Modular Congruence (MITM & CRT Prefix Engine Core) -/

/--
  Exact 2-adic modular congruence for r completed blocks followed by a final
  rise of length `kLast` (meaning `2^kLast | (tEnd + 1)`, i.e., `tEnd + 1 = cLast * 2^kLast`):
    (3^(K_r) * (t_0 + 1) + prefixNegSum bs) % 2^(K_r + kLast + L_r)
      = prefixPosSum bs % 2^(K_r + kLast + L_r).
  Since gcd(3^(K_r), 2^M) = 1, multiplying by 3^(-K_r) mod 2^M recovers the
  exact congruence H_0 == sum_{i=0}^{r-1} 2^(L_i) * A_{K_{i+1}} * (1 - 2^(l_i)) (mod 2^(K + L_r))!
-/
theorem multi_rise_mod_two_pow {bs : List MBlock} {tEnd cLast kLast : Nat}
    (hc : BlockChain bs tEnd)
    (hlast : tEnd + 1 = cLast * 2 ^ kLast) :
    (3 ^ totalK bs * (chainStart bs tEnd + 1) + prefixNegSum bs) %
      2 ^ (totalK bs + kLast + totalL bs) =
    prefixPosSum bs % 2 ^ (totalK bs + kLast + totalL bs) := by
  have hnat := multi_rise_reverse_affine_nat hc
  rw [hnat, hlast]
  have hterm :
      2 ^ (totalK bs + totalL bs) * (cLast * 2 ^ kLast) =
      2 ^ (totalK bs + kLast + totalL bs) * cLast := by
    have hexp : totalK bs + kLast + totalL bs = (totalK bs + totalL bs) + kLast := by omega
    have hpow : 2 ^ (totalK bs + kLast + totalL bs) = 2 ^ (totalK bs + totalL bs) * 2 ^ kLast := by
      rw [hexp, Nat.pow_add]
    rw [hpow]
    ac_rfl
  rw [hterm, Nat.mul_add_mod]

/-! ### 4. Exact Sparse First-Rise Shortening Theorem -/

/--
  Shortening of a block's first rise by `b` odd shortcut steps (for `b <= b0.k`):
    t_short + 1 = b0.c * 3^b * 2^(b0.k - b).
-/
def shortenStart (b0 : MBlock) (b : Nat) : Nat :=
  b0.c * 3 ^ b * 2 ^ (b0.k - b) - 1

/-- Shortened first block when `b < b0.k` (preserving peak `s` and fall `l`!). -/
def shortenBlock (b0 : MBlock) (b : Nat) : MBlock :=
  { t := shortenStart b0 b
    s := b0.s
    c := b0.c * 3 ^ b
    k := b0.k - b
    l := b0.l }

theorem shortenStart_succ_eq {b0 : MBlock} {tNext b : Nat}
    (hb0 : ValidBlock b0 tNext) (_hb_le : b <= b0.k) :
    shortenStart b0 b + 1 = b0.c * 3 ^ b * 2 ^ (b0.k - b) := by
  unfold shortenStart
  have hp1 : b0.c >= 1 := hb0.hc_pos
  have hp2 : 3 ^ b >= 1 := Nat.pow_pos (by decide)
  have hp3 : 2 ^ (b0.k - b) >= 1 := Nat.pow_pos (by decide)
  have hpos : b0.c * 3 ^ b * 2 ^ (b0.k - b) >= 1 :=
    Nat.mul_pos (Nat.mul_pos hp1 hp2) hp3
  omega

/--
  Exact (3/2)^b Scaling Identity (valid for ALL b <= b0.k, pure Nat!):
    2^b * (shortenStart b0 b + 1) = 3^b * (b0.t + 1).
-/
theorem shortenStart_scaling {b0 : MBlock} {tNext b : Nat}
    (hb0 : ValidBlock b0 tNext) (hb_le : b <= b0.k) :
    2 ^ b * (shortenStart b0 b + 1) = 3 ^ b * (b0.t + 1) := by
  rw [shortenStart_succ_eq hb0 hb_le, hb0.ht_eq]
  have hadd : b0.k - b + b = b0.k := by omega
  calc
    2 ^ b * (b0.c * 3 ^ b * 2 ^ (b0.k - b))
        = 3 ^ b * (b0.c * (2 ^ (b0.k - b) * 2 ^ b)) := by ac_rfl
    _ = 3 ^ b * (b0.c * 2 ^ (b0.k - b + b)) := by rw [Nat.pow_add]
    _ = 3 ^ b * (b0.c * 2 ^ b0.k) := by rw [hadd]

/--
  Exact Odd-Step Orbit Match (valid for ALL b <= b0.k!):
  Starting at `b0.t`, taking `b` consecutive odd shortcut steps `x -> (3x + 1)/2`
  (represented as `SyracuseChain 3 1 b0.t (List.replicate b 1)`) lands EXACTLY
  on `shortenStart b0 b`!
-/
theorem shortenStart_syracuse_orbit {b0 : MBlock} {tNext : Nat}
    (hb0 : ValidBlock b0 tNext) :
    ∀ b : Nat, b <= b0.k ->
      SyracuseChain 3 1 b0.t (List.replicate b 1) (shortenStart b0 b) := by
  -- Prove generalized starting from step j up to j + r <= b0.k
  have hgen : ∀ r j : Nat, j + r <= b0.k ->
      SyracuseChain 3 1 (shortenStart b0 j) (List.replicate r 1) (shortenStart b0 (j + r)) := by
    intro r
    induction r with
    | zero =>
      intro j _
      simp [List.replicate]
      exact SyracuseChain.nil _
    | succ r ih =>
      intro j hjr
      simp only [List.replicate]
      have hstep : 3 * shortenStart b0 j + 1 = 2 ^ 1 * shortenStart b0 (j + 1) := by
        have hs1 := shortenStart_succ_eq hb0 (b := j) (by omega)
        have hs2 := shortenStart_succ_eq hb0 (b := j + 1) (by omega)
        have hksub : b0.k - j = (b0.k - (j + 1)) + 1 := by omega
        have hrel : 3 * (shortenStart b0 j + 1) = 2 * (shortenStart b0 (j + 1) + 1) := by
          rw [hs1, hs2, hksub, Nat.pow_succ, Nat.pow_succ]
          ac_rfl
        simp only [Nat.pow_one]
        omega
      have htail := ih (j + 1) (by omega)
      have hidx : j + 1 + r = j + (r + 1) := by omega
      rw [hidx] at htail
      exact SyracuseChain.cons hstep htail
  intro b hb
  have h0 := hgen b 0 (by omega)
  have hstart0 : shortenStart b0 0 = b0.t := by
    have hs0 := shortenStart_succ_eq hb0 (b := 0) (by omega)
    have ht0 := hb0.ht_eq
    simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_zero] at hs0
    omega
  rw [hstart0, Nat.zero_add] at h0
  exact h0

/--
  Shortened First-Block Validity Theorem:
  For any valid block `b0` transitioning to `tNext` and any shortening shift `b < b0.k`,
  `shortenBlock b0 b` is a valid block transitioning to the EXACT SAME `tNext`,
  with the EXACT SAME peak `s` and fall `l`, and odd count `b0.k - b`!
-/
theorem shortenBlock_valid {b0 : MBlock} {tNext b : Nat}
    (hb0 : ValidBlock b0 tNext) (hb_lt : b < b0.k) :
    ValidBlock (shortenBlock b0 b) tNext := by
  have hs_eq := shortenStart_succ_eq hb0 (Nat.le_of_lt hb_lt)
  have h2pow : 2 ^ (b0.k - b) >= 2 := by
    have hpos : b0.k - b >= 1 := by omega
    obtain ⟨m, hm⟩ : ∃ m, b0.k - b = m + 1 := ⟨b0.k - b - 1, by omega⟩
    rw [hm, Nat.pow_succ]
    have hp : 2 ^ m >= 1 := Nat.pow_pos (by decide)
    omega
  have hc3 : b0.c * 3 ^ b >= 1 := Nat.mul_pos hb0.hc_pos (Nat.pow_pos (by decide))
  refine
    { ht_pos := by
        show shortenStart b0 b >= 1
        have hge2 : b0.c * 3 ^ b * 2 ^ (b0.k - b) >= 2 := by
          calc
            b0.c * 3 ^ b * 2 ^ (b0.k - b) >= 1 * 2 := Nat.mul_le_mul hc3 h2pow
            _ = 2 := by decide
        omega
      hc_pos := hc3
      hk_pos := by show b0.k - b >= 1; omega
      hl_pos := hb0.hl_pos
      ht_eq := hs_eq
      hs_eq := by
        show b0.s + 1 = b0.c * 3 ^ b * 3 ^ (b0.k - b)
        rw [hb0.hs_eq, Nat.mul_assoc, ← Nat.pow_add]
        have hadd : b + (b0.k - b) = b0.k := by omega
        rw [hadd]
      hdrop := hb0.hdrop }

/--
  MASTER SPARSE FIRST-RISE SHORTENING THEOREM FOR MULTI-RISE BLOCK CHAINS:
  Given ANY r-block chain `b0 :: rest` transitioning to `tEnd` and ANY shortening
  shift `b < b0.k`, replacing `b0` by `shortenBlock b0 b` gives a valid r-block chain
  `bs' = shortenBlock b0 b :: rest` such that:
    (1) `BlockChain bs' tEnd` holds (exact valid shortened chain!),
    (2) `2^b * (chainStart bs' tEnd + 1) = 3^b * (b0.t + 1)` (multiplies t_0 + 1 by (3/2)^b!),
    (3) `SyracuseChain 3 1 b0.t (List.replicate b 1) (chainStart bs' tEnd)` (real odd-step orbit!),
    (4) `(bs'.map (·.l)) = ((b0 :: rest).map (·.l))` (preserves EVERY fall l_i individually!),
    (5) `totalL bs' = totalL (b0 :: rest)` (preserves total fall L_r!),
    (6) `totalK bs' + b = totalK (b0 :: rest)` (shifts total odd count K_r down by b!),
    (7) For every prefix length `p >= 1`, cumulative odd count shifts down by `b`:
        `totalK (bs'.take p) + b = totalK ((b0 :: rest).take p)`
        and cumulative fall is unchanged:
        `totalL (bs'.take p) = totalL ((b0 :: rest).take p)`!
-/
theorem sparse_first_rise_shortening
    {b0 : MBlock} {rest : List MBlock} {tEnd b : Nat}
    (hc : BlockChain (b0 :: rest) tEnd)
    (hb_lt : b < b0.k) :
    let bs' := shortenBlock b0 b :: rest
    BlockChain bs' tEnd ∧
    2 ^ b * (chainStart bs' tEnd + 1) = 3 ^ b * (b0.t + 1) ∧
    SyracuseChain 3 1 b0.t (List.replicate b 1) (chainStart bs' tEnd) ∧
    bs'.map (·.l) = (b0 :: rest).map (·.l) ∧
    totalL bs' = totalL (b0 :: rest) ∧
    totalK bs' + b = totalK (b0 :: rest) ∧
    (∀ p : Nat, p >= 1 ->
      totalK (bs'.take p) + b = totalK ((b0 :: rest).take p) ∧
      totalL (bs'.take p) = totalL ((b0 :: rest).take p)) := by
  dsimp only
  have hb0_valid : ValidBlock b0 (match rest with | [] => tEnd | b1 :: _ => b1.t) := by
    cases hc with
    | single _ _ hb => exact hb
    | cons _ _ _ _ hb _ => exact hb
  have hc' : BlockChain (shortenBlock b0 b :: rest) tEnd := by
    cases hc with
    | single _ _ hb => exact BlockChain.single _ _ (shortenBlock_valid hb hb_lt)
    | cons _ b2 tail _ hb hrest =>
      exact BlockChain.cons _ b2 tail tEnd (shortenBlock_valid hb hb_lt) hrest
  have hscale : 2 ^ b * (chainStart (shortenBlock b0 b :: rest) tEnd + 1) = 3 ^ b * (b0.t + 1) := by
    simp only [chainStart, shortenBlock]
    exact shortenStart_scaling hb0_valid (Nat.le_of_lt hb_lt)
  have horb : SyracuseChain 3 1 b0.t (List.replicate b 1)
      (chainStart (shortenBlock b0 b :: rest) tEnd) := by
    simp only [chainStart, shortenBlock]
    exact shortenStart_syracuse_orbit hb0_valid b (Nat.le_of_lt hb_lt)
  have hls : (shortenBlock b0 b :: rest).map (·.l) = (b0 :: rest).map (·.l) := rfl
  have hL : totalL (shortenBlock b0 b :: rest) = totalL (b0 :: rest) := rfl
  have hK : totalK (shortenBlock b0 b :: rest) + b = totalK (b0 :: rest) := by
    simp only [totalK, List.map, sumNat, shortenBlock]
    omega
  have hpref : ∀ p : Nat, p >= 1 ->
      totalK ((shortenBlock b0 b :: rest).take p) + b = totalK ((b0 :: rest).take p) ∧
      totalL ((shortenBlock b0 b :: rest).take p) = totalL ((b0 :: rest).take p) := by
    intro p hp
    cases p with
    | zero => omega
    | succ q =>
      simp only [List.take_succ_cons, totalK, totalL, List.map, sumNat, shortenBlock]
      exact ⟨by omega, trivial⟩
  exact ⟨hc', hscale, horb, hls, hL, hK, hpref⟩

/--
  Corollary: Shortened 2-adic modular congruence used directly by the MITM and
  CRT prefix engines (`seven.cpp`, `five780.cpp`, `four.cpp`, `crt.cpp`, `compact.cpp`):
  If `b0 :: rest` is followed by a final rise `kLast` (`tEnd + 1 = cLast * 2^kLast`),
  then shortening by `b < b0.k` yields the exact modular congruence at shortened
  modulus exponent `(totalK (b0 :: rest) - b) + kLast + totalL (b0 :: rest)`!
-/
theorem shortened_multi_rise_mod_two_pow
    {b0 : MBlock} {rest : List MBlock} {tEnd cLast kLast b : Nat}
    (hc : BlockChain (b0 :: rest) tEnd)
    (hlast : tEnd + 1 = cLast * 2 ^ kLast)
    (hb_lt : b < b0.k) :
    let bs' := shortenBlock b0 b :: rest
    (3 ^ totalK bs' * (shortenStart b0 b + 1) + prefixNegSum bs') %
      2 ^ (totalK bs' + kLast + totalL (b0 :: rest)) =
    prefixPosSum bs' % 2 ^ (totalK bs' + kLast + totalL (b0 :: rest)) := by
  dsimp only
  obtain ⟨hc', _, _, _, hL, _, _⟩ := sparse_first_rise_shortening hc hb_lt
  have hmod := multi_rise_mod_two_pow hc' hlast
  simp only [chainStart, shortenBlock] at hmod
  rw [← hL]
  exact hmod

end CollatzCycle
