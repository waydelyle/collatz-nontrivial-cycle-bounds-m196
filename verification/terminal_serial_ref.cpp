// verification/terminal_serial_ref.cpp
// Reference serial C++20/GMP 6-branch terminal search (52-bit fractional scaling,
// 12-member leaf threshold: 445,281 classes, 4,094,159,622 nodes,
// 10,071,037,453 direct tests across all 6 branches, 0 survivors).
// All coefficients derived from the 768-bit Arb-verified gap enclosure.
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using Z = mpz_class;
using U = unsigned __int128;
using I = uint64_t;
constexpr I F = I(1) << 52;
const Z gap("143029621929914979687796153052059906899");
Z bit(int t) { return Z(1) << t; }
Z floorq(Z a, Z b) {
    Z q;
    mpz_fdiv_q(q.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return q;
}
Z ceilq(Z a, Z b) { return -floorq(-a, b); }
Z rem(Z a, Z b) {
    Z x;
    mpz_mod(x.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return x;
}
U wide(Z n) {
    if (n < 0 || n >= bit(128)) throw runtime_error("u128");
    return (U(mpz_getlimbn(n.get_mpz_t(), 1)) << 64) | n.get_ui();
}
Z from64(I x) {
    Z v;
    mpz_set_ui(v.get_mpz_t(), x);
    return v;
}
Z big(U x) { return (from64(I(x >> 64)) << 64) + from64(I(x)); }
int val(U x) {
    if (!x) throw runtime_error("ctz");
    return I(x) ? __builtin_ctzll(I(x)) : 64 + __builtin_ctzll(I(x >> 64));
}
Z p[240];
U small[81];
I delta[90][90], scale[90][90];

struct Search {
    int a, rho, e, hard;
    int gate[15] = {};
    Z G, H, R[12];
    I lower, upper[12];
    U gl, gh;
    I classes = 0, nodes = 0, direct = 0, alive = 0;

    bool gates(U y) {
        if (!(y & 1)) return false;
        for (int j = 1; j <= hard; j++) {
            int k = val(y + 1);
            U w = (y + 1) >> k;
            if (k > 80 || w > ~U(0) / small[k]) {
                Z z = big(y);
                for (; j <= 12; j++) {
                    z += 1;
                    int b = mpz_scan1(z.get_mpz_t(), 0);
                    z >>= b;
                    Z q;
                    mpz_ui_pow_ui(q.get_mpz_t(), 3, b);
                    z = z * q - 1;
                    z >>= mpz_scan1(z.get_mpz_t(), 0);
                    if (z < bit(gate[j])) return false;
                }
                return true;
            }
            U v = w * small[k] - 1;
            y = v >> val(v);
            if (gate[j] >= 128 || y < (U(1) << gate[j])) return false;
        }
        throw runtime_error("gate");
    }

    void dfs(U y, U z, U step, U slope, U hi, int t, int s, int runs, bool odd, I d) {
        ++nodes;
        U last = (hi - y) / step;
        if (last < 12) {
            for (U b = 0; b <= last; b++) {
                ++direct;
                if (gates(y + step * b)) ++alive;
            }
            return;
        }
        if (t >= 85 || z >> 125 || slope > (~U(0) - z) / last) throw runtime_error("depth");
        U maxz = z + slope * last;
        if (maxz >> 125) throw runtime_error("state");
        for (int bitv = 0; bitv <= 1; bitv++) {
            if (!t && !bitv) continue;
            int j = runs + (bitv && !odd);
            if (j > hard) continue;
            if (bitv && !odd && t && (gate[j - 1] >= 128 || maxz < (U(1) << gate[j - 1]))) continue;
            if (!bitv && (gate[j] >= 128 || (maxz >> 1) < (U(1) << gate[j]))) continue;
            I dn = d + (bitv ? delta[t][s] : 0);
            int sn = s + bitv;
            I u = scale[t + 1][sn];
            if (dn + u >= 32 * F) continue;
            U lo = ((gl + dn + u - 1) * lower) >> 32;
            lo = lo > 32 ? lo - 32 : 0;
            U cap = (((gh + dn + sn + (bitv ? u : 0)) * upper[j]) >> 32) + (gh >> 52) + 2;
            U end = min(hi, cap);
            if (end < lo || end < y) continue;
            U b = bitv ^ (z & 1);
            if (lo > y + step * b) b += 2 * ((lo - y - step * b + 2 * step - 1) / (2 * step));
            if (b > last || y + step * b > end) continue;
            U x = z + slope * b;
            dfs(y + step * b, bitv ? (3 * x + 1) / 2 : x / 2, step * 2, bitv ? 3 * slope : slope, end, t + 1, sn, j, bitv, dn);
        }
    }

    void seed(int k, int t, Z A, Z base, Z wmin, Z wmax) {
        Z den = bit(t), mod = p[k];
        Z lo = max(bit(71), ceilq(wmin * mod + A, den));
        Z hi = min(Z(bit(86) - 1), floorq(wmax * mod + A, den));
        if (hi < lo || base > hi) return;
        lo = max(lo, Z(ceilq((den + A) << 200, den * H) - 1));
        hi = min(hi, floorq(A * (G - R[1]) + ((den + A) << 200), den * (G - R[1])));
        if (lo > hi) return;
        Z start = lo + rem(base - lo, mod);
        if (start > hi) return;
        classes++;
        if (A < 0 || A >= (den << 18)) throw runtime_error("gamma");
        gl = wide(floorq(A * from64(F), den));
        gh = wide(ceilq(A * from64(F), den));
        U v = wide(start), step = wide(min(mod, bit(87)));
        dfs(v, v, step, step, wide(hi), 0, 0, 0, false, 0);
    }

    void run() {
        auto clock = chrono::steady_clock::now();
        hard = 11 - a - rho;
        for (int j = 1; j <= 12; j++) gate[j] = j >= hard ? 144 : j >= hard - 3 ? 96 : j == hard - 4 ? 92 : 86;
        int tail = 3 - a - e;
        int b = (a == 1 && rho == 1 && e == 1) ? 92 : 86;
        G = a * gap;
        H = a * (gap + 1) + bit(200 - (tail ? b : 144));
        R[hard] = 200 * bit(56) + tail * bit(200 - b);
        for (int j = hard - 1; j >= 1; j--) R[j] = R[j + 1] + bit(200 - gate[j]);
        if (G <= R[1]) throw runtime_error("gap");
        lower = floorq(bit(180), H).get_ui();
        for (int j = 1; j <= hard; j++) {
            Z c = ceilq(bit(180), G - R[j]);
            if (c >= bit(55)) throw runtime_error("coeff");
            upper[j] = c.get_ui();
        }
        if (e == 0)
            seed(0, 0, 0, 0, bit(71), bit(86) - 1);
        else {
            bool medium = e == 2 && rho == 1;
            int B = medium ? 92 : 86;
            Z wmin = bit(medium ? 86 : 71), wmax = bit(B) - 1;
            int maxk2 = e == 1 ? 0 : medium ? 86 : 137;
            for (int k = e; k <= B + maxk2; k++) {
                int n = mpz_sizeinbase(p[k].get_mpz_t(), 2);
                for (int t = max(k + e, n - 17); t <= n + 24; t++) {
                    Z inv, den = bit(t);
                    if (!mpz_invert(inv.get_mpz_t(), den.get_mpz_t(), p[k].get_mpz_t())) throw runtime_error("inverse");
                    if (e == 1) {
                        Z A = p[k] - bit(k);
                        seed(k, t, A, rem(A * inv, p[k]), wmin, wmax);
                        continue;
                    }
                    for (int i = max(1, k - maxk2); i <= min(B, k - 1); i++) {
                        Z first = (p[i] - bit(i)) * p[k - i], extra = (p[k - i] - bit(k - i)) << i;
                        for (int l = 1; l <= min(t - k - 1, 77); l++) {
                            extra <<= 1;
                            Z A = first + extra;
                            Z base = rem(A * inv, p[k]);
                            if (base < bit(86)) seed(k, t, A, base, wmin, wmax);
                        }
                    }
                }
            }
        }
        cout << "a=" << a << " rho=" << rho << " e=" << e << " hard=" << hard
             << " classes=" << classes << " nodes=" << nodes
             << " direct=" << direct << " survivors=" << alive
             << " ns=" << chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now() - clock).count()
             << endl;
        if (!classes || alive) throw runtime_error("unresolved terminal");
    }
};

int main(int argc, char** argv) {
    p[0] = 1;
    for (int i = 1; i < 240; i++) p[i] = 3 * p[i - 1];
    for (int i = 0; i <= 80; i++) small[i] = wide(p[i]);
    for (int t = 0; t < 90; t++)
        for (int s = 0; s <= t; s++) {
            delta[t][s] = min(from64(32 * F), floorq(bit(t + 52), p[s + 1])).get_ui();
            scale[t][s] = min(from64(32 * F), ceilq(bit(t + 52), p[s])).get_ui();
        }
    int id = 0;
    for (auto search : {Search{1, 0, 0}, Search{1, 1, 1}, Search{1, 1, 2}, Search{1, 2, 2}, Search{2, 0, 0}, Search{2, 1, 1}}) {
        ++id;
        if (argc == 1 || stoi(argv[1]) == id) search.run();
    }
    return 0;
}
