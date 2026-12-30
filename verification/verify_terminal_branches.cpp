// verification/verify_terminal_branches.cpp
// C++20/GMP 6-branch terminal exclusion verifier (53-bit fractional scaling,
// 15-member leaf threshold, 445,281 classes, 3,773,921,295 nodes,
// 11,285,555,068 direct candidates across all 6 branches, 0 survivors).
//
// Build (macOS Homebrew GMP):
//   g++ -O3 -std=c++20 -I/opt/homebrew/include -L/opt/homebrew/lib \
//       verify_terminal_branches.cpp -lgmpxx -lgmp -o verify_terminal_branches
// Run all 6 branches:      ./verify_terminal_branches
// Run single branch (1-6): ./verify_terminal_branches 5
//   Branch order:
//     1: (a=1, rho=0, e=0, hard=10)
//     2: (a=1, rho=1, e=1, hard=9)
//     3: (a=1, rho=1, e=2, hard=9)
//     4: (a=1, rho=2, e=2, hard=8)
//     5: (a=2, rho=0, e=0, hard=9)  [fast: < 1s]
//     6: (a=2, rho=1, e=1, hard=8)  [fast: < 1s]
#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;
using Z = mpz_class;
using Wide = __uint128_t;
using Word = unsigned long;
constexpr Word F = 1UL << 53;
Z pow2(int n) { return Z(1) << n; }
Z P[230], L("143029621929914979687796153052059906899");
Wide convert(const Z& x) {
    assert(x >= 0 && x < pow2(128));
    return (Wide(mpz_getlimbn(x.get_mpz_t(), 1)) << 64) + x.get_ui();
}
Word incr[90][90], scale[90][90];
Wide native[81], lim[81];
int order(Wide y) {
    assert(y);
    return Word(y) ? countr_zero(Word(y)) : 64 + countr_zero(Word(y >> 64));
}

struct Check {
    int a, span, peel, last, gate[13];
    Word roots = 0, nodes = 0, candidates = 0, hits = 0, lb, ub[13];
    Z denLo, denHi;
    Wide bonus;

    bool direct(Wide v) {
        if (!(v & 1)) return false;
        for (int p = 1; p <= 12; p++) {
            Wide h = v + 1;
            if (!h || (h >> 126)) {
                Z z = (Z(Word(v >> 64)) << 64) + Word(v);
                for (; p <= 12; ++p) {
                    ++z;
                    int k = mpz_scan1(z.get_mpz_t(), 0);
                    Z factor;
                    mpz_ui_pow_ui(factor.get_mpz_t(), 3, k);
                    z >>= k;
                    z *= factor;
                    --z;
                    z >>= mpz_scan1(z.get_mpz_t(), 0);
                    if (z < pow2(gate[p])) return false;
                }
                return true;
            }
            int k = order(h);
            h >>= k;
            if (k > 80 || h > lim[k]) {
                Z z = (Z(Word(v >> 64)) << 64) + Word(v);
                for (; p <= 12; ++p) {
                    ++z;
                    int n = mpz_scan1(z.get_mpz_t(), 0);
                    Z factor;
                    mpz_ui_pow_ui(factor.get_mpz_t(), 3, n);
                    z >>= n;
                    z *= factor;
                    --z;
                    z >>= mpz_scan1(z.get_mpz_t(), 0);
                    if (z < pow2(gate[p])) return false;
                }
                return true;
            }
            Wide peak = h * native[k] - 1;
            v = peak >> order(peak);
            if (gate[p] > 127 || !(v >> gate[p])) return false;
        }
        return true;
    }

    void scan(Wide first, Wide end, Wide dx, Wide state, Wide dv, int t, int k, int j, bool prev, Word loss) {
        nodes++;
        if (end - first < dx * 15) {
            for (; first <= end; first += dx) {
                candidates++;
                hits += direct(first);
            }
            return;
        }
        Wide n = (end - first) / dx;
        assert(dv <= (~Wide(0) - state) / n && t < 85);
        Wide top = state + n * dv;
        assert(top < (Wide(1) << 125));
        for (int b = (t == 0); b < 2; b++) {
            int r = j + (b && !prev);
            if (r > last) continue;
            if (!b && (gate[r] >= 127 || !(top >> (1 + gate[r])))) continue;
            if (b && !prev && t && (gate[j] >= 128 || !(top >> gate[j]))) continue;
            Word d = loss + (b ? incr[t][k] : 0), u = scale[t + 1][k + b];
            if (d + u >= 32 * F) continue;
            Wide lower = ((bonus + d + u - 1) * lb) >> 33;
            lower = lower > 32 ? lower - 32 : 0;
            Wide upper = (((bonus + 1 + d + k + b + b * u) * ub[r]) >> 33) + (bonus >> 53) + 3;
            Wide high = min(end, upper);
            if (high < first || high < lower) continue;
            Wide skip = lower <= first ? 0 : (lower - first + dx - 1) / dx;
            skip += ((state + skip) ^ b) & 1;
            if (skip > n) continue;
            Wide begin = first + dx * skip;
            if (begin > high) continue;
            Wide cur = state + dv * skip;
            scan(begin, high, dx * 2, b ? (cur * 3 + 1) >> 1 : cur >> 1, b ? dv * 3 : dv, t + 1, k + b, r, b, d);
        }
    }

    void seed(const Z& power, const Z& two, const Z& c, const Z& residue, int low, int high) {
        Z lo = ((power << low) + c + two - 1) / two, hi = (((power << high) - power) + c) / two;
        Z r = (two + c) << 200;
        Z d = two * denLo;
        lo = max(max(lo, pow2(71)), Z((r - 1) / d));
        hi = min(min(hi, Z(pow2(86) - 1)), Z((c * denHi + r) / (denHi * two)));
        if (lo > hi || residue > hi) return;
        Z y = residue + ((lo - residue + power - 1) / power) * power;
        if (y > hi) return;
        ++roots;
        bonus = convert((c << 53) / two);
        assert(bonus < (Wide(1) << 71));
        Wide step = convert(min(power, pow2(87)));
        scan(convert(y), convert(hi), step, convert(y), step, 0, 0, 0, false, 0);
    }

    void run() {
        last = 11 - a - span;
        int rest = 3 - a - peel, small = (a == 1 && span == 1 && peel == 1) ? 92 : 86;
        denLo = a * (L + 1) + pow2(200 - (rest ? small : 144));
        lb = convert(pow2(180) / denLo);
        assert(lb < (1UL << 55));
        denHi = a * L - 200 * pow2(56) - rest * pow2(200 - small);
        for (int i = 12; i; i--) {
            gate[i] = i >= last ? 144 : i + 3 >= last ? 96 : i + 4 == last ? 92 : 86;
            if (i < last) denHi -= pow2(200 - gate[i]);
            assert(denHi > 0);
            ub[i] = convert((pow2(180) + denHi - 1) / denHi);
            assert(ub[i] < (1UL << 55));
        }
        if (peel == 0)
            seed(1, 1, 0, 0, 71, 86);
        else {
            int low = (peel == 2 && span == 1) ? 86 : 71, high = low == 86 ? 92 : 86;
            int end = peel == 1 ? 0 : (low == 86 ? 86 : 137);
            for (int k = peel; k <= high + end; k++) {
                int bits = mpz_sizeinbase(P[k].get_mpz_t(), 2);
                for (int t = max(k + peel, bits - 17); t <= bits + 24; t++) {
                    Z two = pow2(t), inv;
                    int ok = mpz_invert(inv.get_mpz_t(), two.get_mpz_t(), P[k].get_mpz_t());
                    assert(ok);
                    if (peel == 1) {
                        Z z = P[k] - pow2(k);
                        seed(P[k], two, z, (z * inv) % P[k], low, high);
                        continue;
                    }
                    for (int j = 1; j <= end && j < k; j++)
                        if (k - j <= high) {
                            Z d = P[k] - (P[j] << (k - j)), inc = (P[j] - pow2(j)) << (k - j);
                            for (int f = 1; f <= 77 && f < t - k; f++) {
                                Z c = d + (inc << f), y = (c * inv) % P[k];
                                if (mpz_sizeinbase(y.get_mpz_t(), 2) <= 86) seed(P[k], two, c, y, low, high);
                            }
                        }
                }
            }
        }
        cout << "a=" << a << " rho=" << span << " e=" << peel << " hard=" << last
             << " classes=" << roots << " nodes=" << nodes
             << " direct=" << candidates << " survivors=" << hits << endl;
        assert(roots && !hits);
    }
};

int main(int argc, char** argv) {
    P[0] = 1;
    for (int i = 1; i < 230; i++) P[i] = 3 * P[i - 1];
    for (int i = 0; i <= 80; i++) {
        native[i] = convert(P[i]);
        lim[i] = ~Wide(0) / native[i];
    }
    for (int t = 0; t < 90; t++)
        for (int k = 0; k <= t; k++) {
            Z x = pow2(t + 53);
            incr[t][k] = convert(min(Z(x / P[k + 1]), Z(32 * F)));
            scale[t][k] = convert(min(Z((x + P[k] - 1) / P[k]), Z(32 * F)));
        }
    int target = argc > 1 ? stoi(argv[1]) : 0;
    Check branches[6] = {
        {1, 0, 0}, {1, 1, 1}, {1, 1, 2}, {1, 2, 2}, {2, 0, 0}, {2, 1, 1}
    };
    for (int idx = 0; idx < 6; ++idx) {
        if (target == 0 || target == idx + 1) branches[idx].run();
    }
    return 0;
}
