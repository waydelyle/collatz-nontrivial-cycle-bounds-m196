#!/usr/bin/env python3
"""
verification/generate_growth_tangents.py

Computes rigorous 768-bit flint.arb tangent-envelope constants for the
inductive n = 4, k = 7 asymptotic growth base certificate (beta = 0.230789,
R = 1.2475 => g = exp(0.230789 * 1.2475) = 1.3336363078... < 1.33363631)
and outputs the exact integer input table for verify_growth_n4_k7_boxes.cpp.

Also reports:
  - Ideal n = 3 pair/triple barrier: exp(0.230789 * 2^(1/3)) = 1.337464850154...
  - Local n = 5 central u = 0 point reference: 1.32813520059... (not a global box bound).
"""

import argparse
from pathlib import Path
from flint import arb as R, ctx

ctx.prec = 768
ctx.threads = 1


def down(x: R) -> int:
    return int(x.lower().floor().unique_fmpz())


def up(x: R) -> int:
    return -down(-x)


def generate(out_path: Path) -> None:
    b = R(230789) / 1000000
    D = R(3).log() / R(2).log()
    a = D - 1
    root = (a + (a * a - 4 * b * b * D).sqrt()) / (2 * b)
    assert 1 < root < D
    for x in [root, D]:
        assert b * (x - 1) * (x + D) > a * x * x.log()
    E = (2 * b).exp()
    assert E < R("1.588")

    g_cert = (b * 12475 / 10000).exp()
    g_n3_barrier = (b * R(2).root(3)).exp()
    assert g_cert < R("1.33363631")
    print(f"Certified n=4, k=7 growth base:  {g_cert.str(22)} < 1.33363631")
    print(f"Ideal n=3 pair/triple barrier:   {g_n3_barrier.str(22)}")

    def bound(n: int) -> R:
        T = 9283000 * R(80 if n < 5 else 120).exp()
        r = E * R(-60 if n < 5 else -100).exp()
        V = (50000 + [0, 0, 6, 8, 12, 14][n]) / T
        B = E * (r + (2 * V).sqrt() + 2 * V)
        for _ in range(3, n + 1):
            assert B + E * V < R("0.025")
            B = E * r + (2 * E * (B + E * V)).sqrt()
        print(f"  n={n} Wronskian error B_{n} = {B.str(12)}")
        if n == 2:
            return (1 + r + (2 * V).sqrt() + 3 * V + 1 / T) ** 2 * 100000 / 99999
        return 2 * (1 + B + V + 1 / T) ** n * 100000 / 99999

    def maximum(c: R, k: R, s: R) -> R:
        assert c > 2 and 2 * b * c / (c - 1) < 2
        l = 1 / s
        u = R(3)
        v = l.max(1 / k)
        left = v.log() - k * v

        def fp(val: R) -> R:
            return b * (c * (b * (s - 1 / val)).exp() - 1) - k * val * val

        assert fp(u) < 0
        if fp(l) > 0:
            for _ in range(55):
                m = (l + u) / 2
                if fp(m) > 0:
                    l = m
                else:
                    assert fp(m) < 0
                    u = m
        else:
            assert fp(l) < 0
            u = l
        z = b * (s - 1 / u)
        return left.max(c * (z.exp() - 1) - b * (s - 1 / l) - k * l - s.log())

    S = 10 ** 9
    N = 1024
    with out_path.open("w") as f:
        print(up(S * bound(2)), file=f)
        for n, aa, kk in [(3, [96], [112, 130]), (4, [84, 92], [108, 122, 138]), (5, [68], [120])]:
            z = bound(n)
            for x in aa:
                for y in kk:
                    t = R(x) / 100
                    k = R(y) / 100
                    Z = z.log() + n * (t - 1 - t.log())
                    if n == 5:
                        ref = (-5 * k * b / (Z + 5 * maximum(n * t, k, R(2)))).exp()
                        print(f"Local n=5 central u=0 reference: {ref.str(16)} (point reference, not global box bound)")
                        continue
                    print(
                        n,
                        y,
                        up(S * Z),
                        *(up(S * maximum(n * t, k, R(2 * N) / (N + j))) for j in range(N + 1)),
                        file=f,
                    )
        for j in range(1, 200001):
            print(down(S * (R(j) / 100000).log()), file=f)
    print(f"Wrote tangent table to {out_path} ({out_path.stat().st_size} bytes)")


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate 768-bit Arb tangent table for n=4, k=7 box certification")
    parser.add_argument("--out", type=Path, default=Path("tangent.in"), help="Output tangent table path")
    args = parser.parse_args()
    generate(args.out)


if __name__ == "__main__":
    main()
