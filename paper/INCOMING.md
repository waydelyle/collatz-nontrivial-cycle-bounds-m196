# Elementary Incoming-Run Determinant Lemma

Suppose a Collatz cycle arc ends at an odd local minimum `y` with `1 < y < 2^247`. Let `k` and `ell` denote its last ascending odd run and subsequent even halving run. Assume `ell < 12 * 10^40`, as follows from the refined two-crossing global bound (`K < 6 * 10^40` implies `ell < S < 2K < 12 * 10^40`). Then

    k < 2,000,000,000,000.

This deliberately coarse estimate suffices to gain one prefix segment without appealing to Bennett, Bugeaud, and Mignotte (2012, Theorem 6). Conceptually, the proof belongs to the p-adic interpolation-determinant lineage of Laurent (1991) and Bugeaud & Laurent (1996) on `G_a x G_m`, packaged here as a completely elementary argument using only finite polynomial interpolation, Sylvester resultant rank bounds, the finite binomial theorem, and Legendre's 3-adic factorial bound `v_3(n!) <= n/2`. The large matrix in the proof never needs to be constructed.

## 1. Grid and Full Row Rank

Write `2^ell * y + 1 = 3^k * c`. Thus `3` does not divide `y`, and squaring the congruence `2^ell == -y^(-1) (mod 3^k)` yields

    4^ell == y^(-2) (mod 3^k).

Set the integer parameters

    A = 2,000,000,000,   B = 1,000,   N = A * B = 2,000,000,000,000,
    R = 80,000,000,      S = 400,000.

If `ell < R`, then `3^k <= 2^ell * y + 1 < 2^(2R + 494)` and `2R + 494 < N`, which immediately gives `k < N`. Assume therefore `ell >= R`. For `0 <= r < R` and `0 <= s < S`, evaluate on the grid points

    X = r + ell * s,   Y = 4^r * y^(-2s).

Because `0 <= r < R <= ell`, the `R * S` coordinates `X` are pairwise distinct. We claim that the `N x (RS)` evaluation matrix with rows `X^i Y^j` (`0 <= i < A`, `0 <= j < B`) has full row rank `N` over `Q`.

To prove this, consider any irreducible complex polynomial `F(X, Y)` of bidegree `(d, e)` having `t` zeros on the grid. Discard the factor `Y`, which has no grid zeros. For any nonzero difference `(u, v)` of grid indices (`|u| < R`, `|v| < S`), translation acts by

    (X, Y) -> (X + u + ell * v, q * Y),   q = 4^u * y^(-2v).

The additive shift `u + ell * v` is nonzero (since `|u| < R <= ell`), and the positive rational `q` differs from `1` because `y > 1` is odd (if `u != 0`, `v_2(q) = 2u != 0`; if `u = 0`, `v != 0` and `y > 1` force `q != 1`). The translated irreducible polynomial `F_shift(X, Y) = F(X + u + ell*v, qY)` cannot be proportional to `F(X, Y)`: comparing leading `X`-coefficients at each nonzero `Y`-power `j` would require the proportionality constant to equal `q^j`, forcing only a single `Y`-power to appear; the remaining polynomial in `X` would then be invariant under a nonzero additive shift in characteristic zero, hence constant, leaving only the discarded factor `Y`.

For `e > 0`, `F` and `F_shift` are therefore primitive and coprime over `C(X)` (after clearing denominators and removing contents in `X`). Their `2e x 2e` Sylvester resultant in `Y` is a nonzero polynomial in `X` of degree at most `2de`. Each common finite grid zero `(X, Y)` makes the evaluated Sylvester matrix singular (even if a leading coefficient vanishes), so the resultant vanishes at `X`. Because `X` uniquely determines the first grid point `(r, s)` and the fixed difference `(u, v)` determines the second, at most `2de` ordered pairs of distinct grid zeros of `F` have difference `(u, v)`. For `e = 0`, `F` is linear in `X` and shares no root with its nonzero translate. Since fewer than `4RS` nonzero differences `(u, v)` occur on the grid,

    t * (t - 1) <= 8 * R * S * d * e,   hence   t <= 1 + sqrt(8 * R * S * d * e).

Any nonzero polynomial of bidegree below `(A, B)` has at most `A + B` nonconstant irreducible factors (counted with multiplicity) whose `X`- and `Y`-degrees sum to at most `A` and `B`, respectively. Summing `1 + sqrt(8 R S d e)` over all factors and applying Cauchy-Schwarz yields at most

    A + B + sqrt(8 * R * S * A * B) < R * S

grid zeros, verified directly by `R*S > A + B` and

    (R * S - A - B)^2 - 8 * R * S * A * B = 511,872,003,936,004,000,001,000,000 > 0.

Hence no nonzero `(A, B)`-bidegree polynomial vanishes on all `RS` grid points, proving full row rank `N`.

## 2. 3-Adic Divisibility Versus Magnitude

Select any nonzero `N x N` minor of the evaluation matrix. Suppose for contradiction that `k >= N`. Working in the localization `Z_(3)` (rationals with denominator prime to `3`), `Y == 4^X = (1 + 3)^X (mod 3^N)` holds at every grid point. Because `jX` is a nonnegative integer, the finite binomial theorem gives, in row `(i, j)` at each grid point,

    X^i * Y^j = X^i * sum_{n=0}^{N-1} 3^n * binom(jX, n) + error,

where every error entry is divisible by `3^N` in `Z_(3)`. Expanding the polynomial part in powers of `X`, a term of index `n` contributing to `X^h` satisfies `n >= h - i` and introduces denominator dividing `n!`. By Legendre's formula `v_3(n!) = sum_{l >= 1} floor(n / 3^l) <= n/2`, the coefficient of `X^h` in row `(i, j)` has 3-adic valuation at least

    n - v_3(n!) >= n / 2 >= (h - i) / 2.

Expand the `N x N` determinant by multilinearity across its rows, choosing in each row either a monomial `X^h` (with its coefficient) or the `3^N`-divisible error row. Any nonzero term choosing `p` monomial rows must select `p` distinct degrees `h`, whose sum is at least `p(p - 1)/2`, while `i <= A - 1` in each row and each of the remaining `N - p` error rows contributes `3^N`. Thus the 3-adic valuation of every nonzero summand (and therefore of the determinant itself) is at least

    f(p) = p(p - 1)/4 - p(A - 1)/2 + (N - p) * N >= N(N - 1)/4 - N(A - 1)/2 =: val_lb,

since `4 * (f(p) - f(N)) = (N - p) * (3N - p + 2A - 1) >= 0` for all `0 <= p <= N`. Numerically,

    val_lb = 998,000,000,000,500,000,000,000,   4 * val_lb = 3,992,000,000,002,000,000,000,000.

Now multiply each selected column `(r, s)` by `y^(2s(B - 1))`. Since `gcd(y, 3) = 1`, this preserves nonvanishing and 3-adic valuation while making every entry a positive integer:

    X^i * 4^(r*j) * y^(2s(B - 1 - j)) <= 2^(156*A + (2R + 494S)*B),

because `X < R + 12 * 10^40 * S < 2^156` and `y < 2^247`. Using `N! <= N^N < 2^(41*N)`, the resulting nonzero integer determinant `D` satisfies `|D| < 2^bits`, where

    bits = N * (41 + 156*A + (2R + 494S)*B) = 1,339,200,000,082,000,000,000,000.

Since `3^(val_lb) | D` and `D != 0`, we must have `3^(val_lb) <= |D| < 2^bits`. However, using the elementary inequality `3^2 > 2^3` (i.e. `log_2(3) > 3/2`),

    2 * bits / (3 * val_lb) = 0.89458918... < 1   (equivalently, 8 * bits < 3 * (4 * val_lb)),

and against the exact logarithm denominator `log_2(3) * val_lb`,

    bits / (log_2(3) * val_lb) = 0.84663439... < 1.

Both ratios are strictly below `1`, yielding `2^bits < 3^(val_lb) <= |D| < 2^bits`, a contradiction. Therefore `k < N = 2,000,000,000,000`.

## 3. Formal & Computational Checks

- **Lean 4.37.1 (`lean/CollatzCycle/IncomingDeterminant.lean`):** Formally verifies Legendre's bound `2 * v3Fact n <= n`, exact zero-underflow monotonicity `det_val_mono_nat`, all integer parameter bounds (`R4_rank_ineq`, `R4_short_ell_ineq`, `R4_X_lt_two_pow_156`, `R4_N_lt_two_pow_41`, `R4_two_pow_det_bits_lt_three_pow_det_val`), and the conditional contradiction `R4_incoming_det_impossible`.
- **768-bit Arb & Concrete Integer Matrix Controls (`verification/verify_cuts_arb768.py`):** Verifies all parameter inequalities, both ratios (`0.84663439` and `0.89458918`), and exact `fmpz_mat` rank/valuation tests on finite examples (`N = 6, 12, 20` giving full rank and nonzero cleared minors with `v_3 = 27, 129, 189` respectively).

## References

- Laurent, M. (1991). Sur quelques resultats recents de transcendance. *Asterisque* 198-200:209-230.
- Bugeaud, Y. & Laurent, M. (1996). Minorations effectives de la distance p-adique entre puissances de nombres algebriques. *J. Number Theory* 61(2):311-342.
- Bennett, M. A., Bugeaud, Y., & Mignotte, M. (2012). Perfect powers with few binary digits and related Diophantine problems, II. *Math. Proc. Cambridge Philos. Soc.* 153(3):525-540.
