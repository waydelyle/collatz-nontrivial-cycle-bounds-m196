// verification/verify_growth_n4_k7_boxes.cpp
// Independent 1024-grid integer-dual branch-and-bound verifier for the
// inductive n = 4, k = 7 asymptotic growth base certificate:
//   - Certifies R = 1.2475 (36,683 visited boxes, g < 1.33363631)
//   - Rejects   R = 1.2350 (unresolved box at node 25,669)
// Build: g++ -O3 -std=c++20 verify_growth_n4_k7_boxes.cpp -o verify_growth_n4_k7_boxes
// Run:   ./verify_growth_n4_k7_boxes < tangent.in
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <iostream>
using namespace std;
using I = long;
using U = __uint128_t;
const I N = 1024, S = 1000000000, L = 100000;
struct T {
    I n, k, z, h[N + 1];
} lines[8];
I logs[200001], pairDen, goal, visited;

I cube(U x) {
    I a = cbrtl((long double)x);
    while (U(a) * a * a > x) --a;
    while (U(a + 1) * (a + 1) * (a + 1) <= x) ++a;
    return a;
}
I rt(U x) {
    I a = sqrtl((long double)x);
    while (U(a) * a > x) --a;
    while (U(a + 1) * (a + 1) <= x) ++a;
    return a;
}
using A = array<I, 7>;

// Floating-point simplex produces only a candidate dual hint;
// certification requires exact nonnegative integer dual weights.
bool extra(I* v) {
    double tab[8][140] = {};
    int row[7];
    for (int j = 1; j <= 134; j++) {
        if (j > 127) {
            tab[j - 128][j] = 1;
            continue;
        }
        if (popcount(unsigned(j)) > 4) continue;
        tab[7][j] = double(v[j]) / S;
        for (int i = 0; i < 7; i++) tab[i][j] = (j >> i) & 1;
    }
    for (int i = 0; i < 7; i++) {
        row[i] = 0;
        tab[i][0] = 1;
    }
    for (int it = 0; it < 60; it++) {
        int enter = 0;
        double cost = 1e-9;
        for (int j = 1; j <= 134; j++)
            if (tab[7][j] > cost) {
                cost = tab[7][j];
                enter = j;
            }
        if (!enter) break;
        int out = -1;
        double best = 1e60;
        for (int i = 0; i < 7; i++)
            if (tab[i][enter] > 1e-9 && tab[i][0] / tab[i][enter] < best) {
                best = tab[i][0] / tab[i][enter];
                out = i;
            }
        if (out < 0) return false;
        row[out] = enter;
        double scale = tab[out][enter];
        for (auto& x : tab[out]) x /= scale;
        for (int i = 0; i < 8; i++)
            if (i != out) {
                double a = tab[i][enter];
                for (int j = 0; j <= 134; j++) tab[i][j] -= a * tab[out][j];
            }
    }
    I sum = 0, times[7] = {};
    for (int i = 0; i < 7; i++)
        if (row[i] && row[i] <= 127) {
            if (tab[i][0] <= 0) continue;
            if (!(tab[i][0] >= 0 && tab[i][0] < 2)) return false;
            I w = llround(tab[i][0] * 3603600);
            sum += w * v[row[i]];
            for (int j = 0; j < 7; j++)
                if (row[i] >> j & 1) times[j] += w;
        }
    I k = *max_element(times, times + 7);
    return k > 0 && sum >= k * goal;
}

bool walk(A l, A h) {
    ++visited;
    I radius[7], value[128] = {};
    int split = -1;
    for (int i = 0; i < 7; i++) {
        radius[i] = max({l[i], -h[i], 0L});
        if (split < 0 || h[i] - l[i] > h[split] - l[split]) split = i;
    }
    for (unsigned m = 1; m < 128; m++) {
        int n = popcount(m);
        I best = 0;
        if (n == 1)
            best = (N + radius[countr_zero(m)]) * S / (2 * N);
        else if (n == 2) {
            int i = countr_zero(m), j = bit_width(m) - 1;
            I a = min({l[i] * l[j], h[i] * l[j], l[i] * h[j], h[i] * h[j]});
            best = rt(U(2) * (N * N + a) * S * S * S / (pairDen * N * N));
        } else if (n <= 4) {
            I v = 2 * L;
            unsigned sub = m;
            do {
                I pos = 1, neg = 1;
                for (unsigned p = m; p; p &= p - 1) {
                    int i = countr_zero(p);
                    I x = (sub >> i) & 1 ? h[i] : l[i];
                    pos *= N + x;
                    neg *= N - x;
                }
                constexpr U c = 10000000;
                if (n == 4) {
                    I a = cube(pos * c * c * c / (N * N * N * N)) + cube(neg * c * c * c / (N * N * N * N));
                    v = min(v, I(U(a) * a * a * L / (8 * c * c * c)));
                } else {
                    I a = rt(pos * c * c / (N * N * N)) + rt(neg * c * c / (N * N * N));
                    v = min(v, I(U(a) * a * L / (4 * c * c)));
                }
                if (!sub) break;
                sub = (sub - 1) & m;
            } while (true);
            if (v > 0)
                for (auto& t : lines)
                    if (t.n == n) {
                        I r = logs[v] - t.z;
                        for (unsigned p = m; p; p &= p - 1) r -= t.h[radius[countr_zero(p)]];
                        best = max(best, r * 100 / t.k);
                    }
        }
        if (n > 1) {
            I drop = 0;
            for (unsigned p = m; p; p &= p - 1) drop += value[m ^ (p & -p)];
            best = max(best, drop / (n - 1));
            for (unsigned p = (m - 1) & m; p; p = (p - 1) & m)
                if (p > m / 2) best = max(best, value[p] + value[m ^ p]);
            if (n >= 3)
                for (unsigned p = m; p; p &= p - 1)
                    for (unsigned q = p & (p - 1); q; q &= q - 1) {
                        unsigned i = p & -p, j = q & -q;
                        best = max(best, (value[m ^ i] + value[m ^ j] + value[i | j]) / 2);
                    }
        }
        value[m] = best;
    }
    if (value[127] >= goal || extra(value)) return true;
    if (h[split] - l[split] <= 1) {
        cout << "unresolved " << value[127] << " vs " << goal << " box ";
        for (int i = 0; i < 7; i++) cout << l[i] << "," << h[i] << " ";
        cout << endl;
        return false;
    }
    I mid = (h[split] + l[split]) >> 1;
    for (int branch = 1; branch >= 0; --branch) {
        A a = l, b = h;
        if (branch)
            a[split] = mid;
        else
            b[split] = mid;
        for (int i = 5; i >= 0; i--) b[i] = min(b[i], b[i + 1]);
        a[0] = max(a[0], -b[6]);
        a[6] = max(a[6], -b[0]);
        for (int i = 1; i < 7; i++) a[i] = max(a[i], a[i - 1]);
        bool feasible = true;
        for (int i = 0; i < 7; i++)
            if (a[i] > b[i]) feasible = false;
        if (feasible && !walk(a, b)) return false;
    }
    return true;
}

int main() {
    cin >> pairDen;
    for (auto& t : lines) {
        cin >> t.n >> t.k >> t.z;
        for (auto& x : t.h) cin >> x;
    }
    for (int i = 1; i <= 200000; i++) cin >> logs[i];
    assert(cin && logs[100000] == 0);
    for (I r : {12475, 12350}) {
        goal = (7 * S * 10000 + r - 1) / r;
        visited = 0;
        A l, h;
        l.fill(-N);
        h.fill(N);
        l.back() = 0;
        bool ok = walk(l, h);
        cout << "R=" << r << "/10000 result=" << (ok ? "CERTIFIED" : "REJECTED")
             << " visited=" << visited << endl;
        assert(ok == (r == 12475));
    }
    return 0;
}
