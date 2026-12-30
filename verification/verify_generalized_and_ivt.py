#!/usr/bin/env python3
"""
verification/verify_generalized_and_ivt.py

Standalone 768-bit flint.arb verifier for:
  1. Parameterized hypothetical-floor single-step screens (at assumed n_min > 2^71;
     note that 2^71 is computationally verified ONLY for 3n + 1, NOT for 3n - 1 or 5n + 1):
       - 3n - 1: M* = 96 (226 records to 10^30, tail ratio 3.874e-6, first survivor m=97)
       - 5n + 1: M* = 52 under floor log2(3t+1) >= 72 (122 records, tail ratio 1.668e-6,
                 first survivor m=53, j=2); AND under the sharper valid floor
                 log2(3*2^71 + 1) ~ 72.585, the m=53 survivor is excluded (tail < 3.874e-6)
                 and the first survivor shifts to m=54, j=3.
  2. Sharp continuous-run-length relaxation for 3n + 1 (real k_j, integral K, S, m):
       - Excludes m <= 91 (163 records to 10^30, tail ratio 3.873e-7).
       - Encloses an exact IVT closure witness at m = 92, (K, S) = (Q_43, P_43)
         to width < 2.83e-73 (< 10^-65) via 240 rigorous bisections.
  3. Positive falsification controls: all 4 explicit nontrivial cycles for 3n - 1 and 5n + 1
     survive their respective screens strictly.
"""

from __future__ import annotations

from flint import arb as R, ctx

ctx.prec = 768
ctx.threads = 1

L = R(2).log()
T = R(3).log()
X = 2 ** 71


def exact(a: R) -> int:
    return int(a.floor().unique_fmpz())


def convergents():
    x = T / L
    p0, q0 = 0, 1
    p1, q1 = 1, 0
    for i in range(46):
        n = exact(x)
        p0, p1 = p1, p0 + n * p1
        q0, q1 = q1, q0 + n * q1
        assert abs(p1 * q0 - p0 * q1) == 1
        assert (-1) ** (i + 1) * (p1 * L - q1 * T) > 0
        x = 1 / (x - n)
        yield p1, q1


def records(p: int, sign: int, cut: int):
    u, v, w, z = 0, 1, 1, 0
    logp = R(p).log()
    while v + z <= cut:
        assert w * v - z * u == 1
        a, b = u + w, v + z
        gap = a * L - b * logp
        if gap < 0:
            u, v = a, b
        else:
            assert gap > 0
            w, z = a, b
        if sign * gap > 0:
            yield a, b, abs(gap)


def verify_screen(p: int, sgn: int, m_excl: int, expected_records: int, expected_K: int, floor_val: R) -> None:
    lp = R(p).log()
    d = lp / L
    cut = 10 ** 30
    adj = 1 + R(2) ** -70
    assert (d + 1) / lp + 1 < 4
    log_u = (4 * R(cut)).log() + R(".38")
    assert log_u > 30
    ratios = {}
    for r in (m_excl, m_excl + 1):
        ratio = (d ** r - 1) / (d - 1) * (R(2 * r).log() + R("17.9") * lp * log_u ** 2) / (cut * L)
        assert ratio < 1
        ratios[r] = ratio
    rec = list(records(p, sgn, cut))
    assert len(rec) == expected_records

    def test_m(r: int):
        geom = [R(0)]
        for _ in range(r):
            geom.append(1 + geom[-1] * d)
        for a, b, g in rec:
            for j in range(1, r + 1):
                H = (adj * (1023 * j + r) / (1024 * g)).log() / L
                if H < floor_val:
                    continue
                assert H > floor_val
                maxK = (geom[r - j + 1] + j - 1) * (H + 10 * (j > 1))
                if maxK > b:
                    return (a, b, j, H.str(12), maxK.str(12))
                assert maxK < b
        return None

    assert test_m(m_excl) is None
    hit = test_m(m_excl + 1)
    assert hit is not None and hit[1] == expected_K
    print(f"[PASS] {p}n{'+' if sgn > 0 else '-'}1 (floor={floor_val.str(8)}): "
          f"M*={m_excl}, records={len(rec)}, tail={ratios[m_excl].str(8)}, "
          f"first survivor m={m_excl + 1}, K={hit[1]}, j={hit[2]}")


def verify_witness(p: int, sgn: int, seq: list[int]) -> bool:
    if len(set(seq)) != len(seq):
        return False
    vals = []
    for x, y in zip(seq, seq[1:] + seq[:1]):
        z = x * p + sgn
        v = (z & -z).bit_length() - 1
        if not (x > 0 and x % 2 and z == y << v and v >= 1):
            return False
        vals.append(v)
    S = sum(vals)
    K = len(seq)
    m = sum(v >= 2 for v in vals)
    g = sgn * (S * L - K * R(p).log())
    assert 0 < g < R(m) / ((p - 2) * min(seq) - (sgn < 0))
    h = [(p - 2) * x + sgn for x in seq]
    small = [x for x, e in zip(h, vals[-1:] + vals[:-1]) if e > 1]
    j = sum(x <= 1024 * min(h) for x in small)
    d = R(p).log() / L
    H = ((1 + R(2) / min(h)) * (1023 * j + m) / (1024 * g)).log() / L
    assert H > R(min(h)).log() / L and K < (H + 10 * (j > 1)) * ((d ** (m - j + 1) - 1) / (d - 1) + j - 1)
    return True


def main() -> None:
    cf = list(convergents())
    P, Q = cf[43]

    # 1. Positive controls
    for p, sgn, seq in [
        (3, -1, [5, 7]),
        (3, -1, [17, 25, 37, 55, 41, 61, 91]),
        (5, 1, [13, 33, 83]),
        (5, 1, [17, 43, 27]),
    ]:
        assert verify_witness(p, sgn, seq)
    print("[PASS] All 4 explicit nontrivial cycle positive controls (3n-1 and 5n+1) verified")

    # 2. IVT continuous-run-length relaxation witness at m = 92, (K, S) = (Q_43, P_43)
    def closure(h: R) -> R:
        first = h * L
        v = first
        remain = R(Q)
        for _ in range(91):
            assert v > 72 * L
            remain -= v / L
            v *= T / L
            v += (-v).exp().log1p() - L
        assert v > 72 * L and 1 < remain < v / L and P - Q > 91
        peak = v + (T - L) * remain
        return (peak + (-(-peak).exp()).log1p() - (P - Q - 91) * L) - (first + (-(-first).exp()).log1p())

    for m in range(32):
        closure(R(73) + R(2 * m + 1) / 128 + R(0, "0.0078125"))
    low, high = R(73), R(147) / 2
    assert closure(low) > 0 and closure(high) < 0
    for _ in range(240):
        mid = (low + high) / 2
        val = closure(mid)
        if val > 0:
            low = mid
        else:
            assert val < 0
            high = mid
    assert closure(low) > 0 and closure(high) < 0 and (high - low) < R("1e-65")
    print(f"[PASS] IVT m=92 closure witness enclosed to width {(high - low).str(8)} < 1e-65:")
    print(f"       h_0* = {low.str(74)}")

    # 3. Parameterized screens at assumed floor n_min > 2^71
    verify_screen(3, -1, 96, 226, 127940101513462006853, R(71))
    verify_screen(5, 1, 52, 122, 427478890695834754646, R(72))
    # Sharper valid floor log2(3 * 2^71 + 1) ~ 72.5849625007 removes the m=53 survivor!
    sharper_floor_5 = (3 * R(X) + 1).log() / L
    verify_screen(5, 1, 53, 122, 427478890695834754646, sharper_floor_5)
    verify_screen(3, 1, 91, 163, Q, R(71))

    print("\nALL GENERALIZED MAP & IVT RELAXATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
