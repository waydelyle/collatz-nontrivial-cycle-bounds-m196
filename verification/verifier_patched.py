#!/usr/bin/env python3
"""
verification/verifier_patched.py

Patched companion verifier extending the immutable baseline verifier
(baseline SHA-256: 9fe0cfbde747d6524d3cc84d6af004c211cde4363aaa5488158ea071f810d431).

Corrections applied over the baseline verifier:
  1. PC-2 (Steiner m=1 tail, k >= 5001): In Laurent (2008, Cor. 2, Table 1, p. 328),
     the rational case requires both logarithmic height parameters a_1, a_2 >= 1.
     Replaced a_1 = ln 2 with a_1 = 1:
       25.2 * max(10, ln(3k) + 0.38)^2 * 1 * ln 3 < (k - 1) * ln 2
     (2768.503 < 3465.735 at k = 5001, with smaller derivative thereafter).
     Aligned the PC-2 docstring with the exact loop 1..5000.
  2. PC-3 (Simons m=2 tail, K >= 20000): Replaced a_1 = ln 2 with a_1 = 1:
       25.2 * max(10, ln(3K) + 0.38)^2 * 1 * ln 3 < (K / log2(6)) * ln 2 - ln 4
     (3586.657 < 5361.532 at K = 20000, with smaller derivative thereafter).
     Replaced Python built-in max() on arb objects with strict interval arb.max().
"""

import argparse
import json
import math
import sys
from typing import Any, Dict, List, Tuple

from flint import arb, ctx

DEFAULT_PREC = 512


def set_prec(prec: int = DEFAULT_PREC) -> None:
    if prec < 256:
        raise ValueError(f"Precision {prec} < 256 bits is forbidden for rigorous verification.")
    ctx.prec = prec


def exact_log2_q(q: int, prec: int = DEFAULT_PREC) -> Tuple[arb, arb, arb]:
    """Return rigorous arb balls for (ln(2), ln(q), log_2(q))."""
    set_prec(prec)
    ln2 = arb(2).log()
    lnq = arb(q).log()
    return ln2, lnq, lnq / ln2


def certified_cf_log2_q(q: int, num_terms: int, prec: int = DEFAULT_PREC) -> List[Dict[str, Any]]:
    """Compute exact continued-fraction convergents of log_2(q) via flint.arb."""
    set_prec(prec)
    ln2, lnq, x = exact_log2_q(q, prec)
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    rows = []
    for n in range(num_terms):
        a_n = int(x.floor().unique_fmpz())
        frac = x - arb(a_n)
        if not (frac > arb(0) and frac < arb(1)):
            raise RuntimeError(f"Insufficient arb precision at CF step {n}; increase prec.")
        p_n = a_n * p_m1 + p_m2
        q_n = a_n * q_m1 + q_m2
        lam = arb(p_n) * ln2 - arb(q_n) * lnq
        sign = 1 if lam > arb(0) else (-1 if lam < arb(0) else 0)
        if sign == 0:
            raise RuntimeError(f"Ball contains 0 at step {n}; increase prec.")
        rows.append({
            "n": n,
            "a_n": a_n,
            "p_n": p_n,
            "q_n": q_n,
            "sign": sign,
            "lam_lower": float(lam.lower()) if sign > 0 else float((-lam).lower()),
            "lam_upper": float(lam.upper()) if sign > 0 else float((-lam).upper()),
            "lam_arb": lam,
        })
        x = arb(1) / frac
        p_m2, p_m1 = p_m1, p_n
        q_m2, q_m1 = q_m1, q_n
    return rows


def verify_explicit_cycle(q: int, d: int, odd_seq: List[int]) -> Dict[str, Any]:
    """Verify an explicit cycle of T_{q,d}(x) = (q*x + d) / 2^{v_2(q*x + d)}."""
    if not odd_seq:
        return {"valid": False, "reason": "Empty sequence"}
    K = len(odd_seq)
    if len(set(odd_seq)) != K:
        return {"valid": False, "reason": "Non-primitive or duplicate odd elements"}
    exps = []
    for i, x in enumerate(odd_seq):
        if x % 2 == 0:
            return {"valid": False, "reason": f"Element {x} is not odd"}
        val = q * x + d
        if val == 0:
            return {"valid": False, "reason": f"q*x+d = 0 at {x}"}
        a = 0
        tmp = abs(val)
        while tmp % 2 == 0:
            tmp //= 2
            a += 1
        nxt = val // (2 ** a)
        expected_nxt = odd_seq[(i + 1) % K]
        if nxt != expected_nxt:
            return {
                "valid": False,
                "reason": f"Transition mismatch at idx {i}: ({q}*{x}+{d})/2^{a} = {nxt} != {expected_nxt}",
            }
        exps.append(a)

    S = sum(exps)
    A = 0
    rhs = 0
    for j in range(K):
        rhs += (q ** (K - 1 - j)) * (2 ** A)
        A += exps[j]
    rhs *= d
    lhs = odd_seq[0] * (2 ** S - q ** K)
    if lhs != rhs:
        return {"valid": False, "reason": f"Exact cycle equation failed: {lhs} != {rhs}"}

    m_minima = sum(1 for a in exps if a >= 2)
    return {
        "valid": True,
        "q": q,
        "d": d,
        "K": K,
        "S": S,
        "exps": exps,
        "m_minima": m_minima,
        "min_elem": min(odd_seq),
        "max_elem": max(odd_seq),
        "x0_exact_match": True,
    }


def verify_eliahou_bound(n_min_int: int, claimed_min_S: int, claimed_min_K: int, prec: int = DEFAULT_PREC) -> Dict[str, Any]:
    """Verify Eliahou's (1993) lower bound for nontrivial positive 3n+1 cycles with min >= n_min_int."""
    set_prec(prec)
    ln2, ln3, log2_3 = exact_log2_q(3, prec)
    rhs_per_q = (arb(1) + arb(1) / (arb(3) * arb(n_min_int))).log()
    rows = certified_cf_log2_q(3, 80, prec)
    threshold_slope = rhs_per_q / ln2

    best_violators = []
    min_surviving_q = None
    min_surviving_p = None

    candidates = [(rows[1]["p_n"], rows[1]["q_n"], "conv_1")]
    for idx in range(3, len(rows), 2):
        p_prev_odd = rows[idx - 2]["p_n"]
        q_prev_odd = rows[idx - 2]["q_n"]
        p_even = rows[idx - 1]["p_n"]
        q_even = rows[idx - 1]["q_n"]
        a_odd = rows[idx]["a_n"]
        for t in range(1, a_odd + 1):
            p = p_prev_odd + t * p_even
            q = q_prev_odd + t * q_even
            tag = f"conv_{idx}" if t == a_odd else f"semiconv_{idx}_t{t}"
            candidates.append((p, q, tag))
        if rows[idx]["q_n"] > claimed_min_K * 10:
            break

    for p, q, tag in candidates:
        slope = arb(p) / arb(q) - log2_3
        if not (slope > arb(0)):
            raise RuntimeError(f"Upper candidate {p}/{q} ({tag}) not strictly > log_2(3)")
        if slope > threshold_slope:
            continue
        elif slope < threshold_slope:
            if min_surviving_q is None:
                min_surviving_q = q
                min_surviving_p = p
            if q < claimed_min_K or p < claimed_min_S:
                best_violators.append({"p": p, "q": q, "tag": tag})
        else:
            raise RuntimeError(f"Ball overlap at {p}/{q}; increase arb precision")

    ok = (
        len(best_violators) == 0
        and min_surviving_q is not None
        and min_surviving_q >= claimed_min_K
        and min_surviving_p >= claimed_min_S
    )
    return {
        "valid": ok,
        "n_min": n_min_int,
        "claimed_min_K": claimed_min_K,
        "claimed_min_S": claimed_min_S,
        "certified_min_K": min_surviving_q,
        "certified_min_S": min_surviving_p,
        "violators": best_violators,
    }


def verify_steiner_m1(prec: int = DEFAULT_PREC) -> Dict[str, Any]:
    """
    Independently verify Steiner's (1977) theorem: no nontrivial positive 1-cycle (m=1) exists.
    Checks ALL k from 1 to 5000 via exact integer arithmetic and certifies the tail k >= 5001
    via Laurent (2008, Cor. 2, Table 1, p. 328) with valid rational height parameters
    a_1 = max(1, ln 2) = 1, a_2 = ln 3 > 1, m = 10, C = 25.2, and b' = S/ln 3 + k/1 < 3k
    (since S < 2k):
      25.2 * max(10, ln(3k) + 0.38)^2 * 1 * ln 3 < (k - 1) * ln 2.
    """
    set_prec(prec)
    ln2, ln3, log2_3 = exact_log2_q(3, prec)
    solutions = []
    for k in range(1, 5001):
        S_est = int((arb(k) * log2_3).ceil().unique_fmpz())
        l = S_est - k
        p2S = 1 << S_est
        p3k = 3 ** k
        assert p2S > p3k and (p2S >> 1) < p3k, f"Exact bracket failed at k={k}"
        denom = p2S - p3k
        num = (1 << l) - 1
        if denom <= num and num % denom == 0:
            c = num // denom
            t0 = c * (1 << k) - 1
            solutions.append({"k": k, "l": l, "c": c, "t0": t0})

    # Corrected Laurent (2008, Cor. 2) tail for k >= 5001 using a_1 = 1 >= ln 2, a_2 = ln 3 > 1.
    # For any 1-cycle with k >= 5001, S < 2k => b' = S/ln 3 + k/1 < 3k.
    assert arb(2) / ln3 + arb(1) < arb(3)
    k0 = 5001
    h_prime = (arb(3 * k0).log() + arb("0.38")).max(arb(10))
    laurent_exp = arb("25.2") * h_prime * h_prime * arb(1) * ln3
    steiner_exp = arb(k0 - 1) * ln2
    tail_certified = bool(laurent_exp < steiner_exp)
    # Monotonicity for k >= k0: d/dk (25.2 * h'^2 * ln 3) = 50.4 * h' * ln 3 / k < ln 2
    deriv_ok = bool(arb("50.4") * h_prime * ln3 / arb(k0) < ln2)

    only_trivial = solutions == [{"k": 1, "l": 1, "c": 1, "t0": 1}]
    return {
        "valid": bool(only_trivial and tail_certified and deriv_ok),
        "solutions_up_to_5000": solutions,
        "laurent_exp_at_5001": float(laurent_exp.upper()),
        "steiner_exp_at_5001": float(steiner_exp.lower()),
        "tail_certified": tail_certified and deriv_ok,
    }


def verify_simons_m2(prec: int = DEFAULT_PREC) -> Dict[str, Any]:
    """
    Independently verify Simons's (2005) theorem: no nontrivial positive 2-cycle (m=2) exists.
    Certifies the tail K >= 20000 via Laurent (2008, Cor. 2, Table 1, p. 328) with valid
    rational height parameters a_1 = 1, a_2 = ln 3, m = 10, C = 25.2, b' = S/ln 3 + K < 3K:
      25.2 * max(10, ln(3K) + 0.38)^2 * 1 * ln 3 < (K / log2(6)) * ln 2 - ln 4,
    and exhausts all surviving (K, S) pairs for 2 <= K <= 20000 in exact integer arithmetic.
    """
    set_prec(prec)
    ln2, ln3, log2_3 = exact_log2_q(3, prec)
    log2_6 = arb(6).log() / ln2  # 1 + log_2(3)

    assert arb(2) / ln3 + arb(1) < arb(3)
    K_tail = 20000
    h_prime = (arb(3 * K_tail).log() + arb("0.38")).max(arb(10))
    lhs_laurent = arb("25.2") * h_prime * h_prime * arb(1) * ln3
    rhs_m2 = (arb(K_tail) / log2_6) * ln2 - arb(4).log()
    deriv_ok = bool(arb("50.4") * h_prime * ln3 / arb(K_tail) < ln2 / log2_6)
    tail_ok = bool(lhs_laurent < rhs_m2 and deriv_ok)

    surviving_KS = []
    for K in range(2, K_tail + 1):
        S_min = int((arb(K) * log2_3).ceil().unique_fmpz())
        # Strict interval maximum (no Python built-in max on arb objects)
        t0_lb = arb(3).max(arb(2) ** (arb(K) / log2_6) - arb(1))
        lam_ub = arb(2) / t0_lb
        S = S_min
        while True:
            lam = arb(S) * ln2 - arb(K) * ln3
            if lam > lam_ub:
                break
            surviving_KS.append((K, S))
            S += 1

    nontrivial_found = []
    for K, S in surviving_KS:
        L = S - K
        if L < 2:
            continue
        denom = (1 << S) - (3 ** K)
        if denom <= 0:
            continue
        for k0 in range(1, K):
            k1 = K - k0
            term1 = (3 ** k1) * ((3 ** k0) - (1 << k0))
            diff1 = (3 ** k1) - (1 << k1)
            for l0 in range(1, L):
                num = term1 + (1 << (k0 + l0)) * diff1
                if num % denom == 0:
                    t0 = num // denom
                    if t0 >= 1 and t0 % 2 == 1 and ((t0 + 1) % (1 << k0) == 0):
                        s0 = ((t0 + 1) // (1 << k0)) * (3 ** k0) - 1
                        if s0 % (1 << l0) == 0:
                            t1 = s0 // (1 << l0)
                            if t1 > t0 and t1 % 2 == 1 and ((t1 + 1) % (1 << k1) == 0):
                                nontrivial_found.append({"K": K, "S": S, "k0": k0, "l0": l0, "t0": t0, "t1": t1})

    return {
        "valid": bool(tail_ok and len(nontrivial_found) == 0),
        "K_tail": K_tail,
        "laurent_exp_at_20000": float(lhs_laurent.upper()),
        "simons_exp_at_20000": float(rhs_m2.lower()),
        "tail_ok": tail_ok,
        "num_surviving_KS": len(surviving_KS),
        "max_surviving_K": max((k for k, _ in surviving_KS), default=0),
        "nontrivial_2cycles_found": nontrivial_found,
    }


def verify_parity_tree_completeness(S: int, K: int, pruned_prefixes: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Verify completeness and soundness of a parity-vector elimination tree for (K, S)."""
    total_compositions = math.comb(S - 1, K - 1)
    seen_prefixes = set()
    covered = 0
    errors = []

    sorted_nodes = sorted(pruned_prefixes, key=lambda x: len(x["prefix"]))
    for node in sorted_nodes:
        pref = tuple(node["prefix"])
        for r in range(1, len(pref)):
            if pref[:r] in seen_prefixes:
                errors.append(f"Overlapping prefix {pref} subsumed by {pref[:r]}")
        if pref in seen_prefixes:
            errors.append(f"Duplicate prefix {pref}")
        seen_prefixes.add(pref)

        r = len(pref)
        s_used = sum(pref)
        if r > K or s_used > S or any(a < 1 for a in pref):
            errors.append(f"Invalid prefix {pref} for (K={K}, S={S})")
            continue
        rem_k = K - r
        rem_s = S - s_used
        if rem_k == 0:
            if rem_s != 0:
                errors.append(f"Full-length prefix {pref} has sum {s_used} != {S}")
                continue
            weight = 1
            A = 0
            C_val = 0
            for j, a in enumerate(pref):
                C_val += (3 ** (K - 1 - j)) * (2 ** A)
                A += a
            D = (1 << S) - (3 ** K)
            if D > 0 and C_val % D == 0:
                n0 = C_val // D
                if n0 > 1 and n0 % 2 == 1:
                    errors.append(f"SOUNDNESS VIOLATION: full leaf {pref} yields nontrivial cycle n0={n0}")
        else:
            if rem_s < rem_k:
                continue
            weight = math.comb(rem_s - 1, rem_k - 1)
            reason = node.get("reason", "")
            if reason == "2adic_impossible":
                A = 0
                C_pref = 0
                for j, a in enumerate(pref):
                    C_pref += (3 ** (K - 1 - j)) * (1 << A)
                    A += a
                mod = 1 << s_used
                D_mod = ((1 << S) - (3 ** K)) % mod
                inv_D = pow(D_mod, -1, mod)
                n0_mod = (C_pref * inv_D) % mod
                cur = n0_mod
                actual_ok = (cur % 2 == 1)
                rem_bits = s_used
                if actual_ok:
                    for a in pref:
                        val = 3 * cur + 1
                        if a > rem_bits:
                            break
                        if val % (1 << a) != 0:
                            actual_ok = False
                            break
                        if a < rem_bits and (val // (1 << a)) % 2 == 0:
                            actual_ok = False
                            break
                        cur = (val // (1 << a)) % (1 << (rem_bits - a))
                        rem_bits -= a
                if actual_ok:
                    errors.append(f"SOUNDNESS VIOLATION: prefix {pref} valid mod 2^{s_used} at n0={n0_mod}")
            elif reason == "exact_divisibility_mod_p":
                p_mod = int(node["prime"])
                D = (1 << S) - (3 ** K)
                if D % p_mod != 0:
                    errors.append(f"Invalid prime {p_mod}: does not divide 2^{S}-3^{K}")
            elif reason == "n_min_ub_contradiction":
                n_min_req = int(node["n_min_req"])
                comp = list(pref) + [rem_s - rem_k + 1] + [1] * (rem_k - 1)
                A = 0
                C_max = 0
                for j, a in enumerate(comp):
                    C_max += (3 ** (K - 1 - j)) * (2 ** A)
                    A += a
                D = (1 << S) - (3 ** K)
                if D <= 0 or C_max >= n_min_req * D:
                    errors.append(f"SOUNDNESS VIOLATION: prefix {pref} has C_max/D >= {n_min_req}")
            else:
                errors.append(f"Unrecognized pruning reason '{reason}' at prefix {pref}")

        covered += weight

    if covered != total_compositions:
        errors.append(f"INCOMPLETE TREE: covered {covered} of {total_compositions} compositions")

    return {
        "valid": len(errors) == 0,
        "S": S,
        "K": K,
        "total_compositions": total_compositions,
        "covered": covered,
        "errors": errors,
    }


def verify_claimed_m_cycle_bound_against_witnesses(
    q: int, d: int, claimed_max_m: int, n_min: int, witnesses: List[List[int]]
) -> Dict[str, Any]:
    """Check that no explicit cycle witness contradicts the claimed bound."""
    contradictions = []
    for seq in witnesses:
        res = verify_explicit_cycle(q, d, seq)
        if not res["valid"]:
            continue
        if res["min_elem"] >= n_min and res["m_minima"] <= claimed_max_m:
            contradictions.append(res)
    return {
        "valid": len(contradictions) == 0,
        "q": q,
        "d": d,
        "claimed_max_m": claimed_max_m,
        "n_min": n_min,
        "contradictions": contradictions,
    }


def verify_float64_log2_3_audit(claimed_K: int, claimed_S: int, claimed_lam_f64: float, prec: int = DEFAULT_PREC) -> Dict[str, Any]:
    """Reject float64 catastrophic cancellation errors on Lambda = S*ln(2) - K*ln(3)."""
    set_prec(prec)
    ln2, ln3, _ = exact_log2_q(3, prec)
    true_lam = arb(claimed_S) * ln2 - arb(claimed_K) * ln3
    if not (true_lam > arb(0)):
        return {"valid": False, "reason": "True Lambda <= 0 (sign error or invalid pair)"}
    err = abs(arb(claimed_lam_f64) - true_lam) / true_lam
    if not (err < arb("1e-6")):
        return {
            "valid": False,
            "reason": f"Catastrophic float64 error: claimed={claimed_lam_f64}, true={true_lam.str(12)}, rel_err={float(err.upper()):.3e}",
        }
    return {"valid": True, "true_lam": true_lam.str(15)}


def run_self_test() -> int:
    print("=" * 72)
    print("PATCHED RIGOROUS VERIFIER SELF-TEST (POSITIVE & HOSTILE CONTROLS)")
    print("=" * 72)
    all_ok = True

    print("\n[POSITIVE CONTROLS]")
    pc1 = verify_eliahou_bound(2 ** 40, 17087915, 10781274)
    print(f"PC-1 Eliahou (1993, n_min=2^40): {'PASS' if pc1['valid'] else 'FAIL'} "
          f"(certified K>={pc1['certified_min_K']}, S>={pc1['certified_min_S']})")
    all_ok &= pc1["valid"]

    pc2 = verify_steiner_m1()
    print(f"PC-2 Steiner (1977, m=1, corrected Laurent a1=1): {'PASS' if pc2['valid'] else 'FAIL'} "
          f"(at k=5001: {pc2['laurent_exp_at_5001']:.3f} < {pc2['steiner_exp_at_5001']:.3f})")
    all_ok &= pc2["valid"]

    pc3 = verify_simons_m2()
    print(f"PC-3 Simons (2005, m=2, corrected Laurent a1=1): {'PASS' if pc3['valid'] else 'FAIL'} "
          f"(at K=20000: {pc3['laurent_exp_at_20000']:.3f} < {pc3['simons_exp_at_20000']:.3f}, "
          f"checked {pc3['num_surviving_KS']} surviving pairs)")
    all_ok &= pc3["valid"]

    witness_tests = [
        ("3n+1 trivial {1}", 3, 1, [1], 1, 1, 2),
        ("3n-1 cycle {1}", 3, -1, [1], 1, 1, 1),
        ("3n-1 cycle {5,7}", 3, -1, [5, 7], 2, 1, 3),
        ("3n-1 cycle {17,...}", 3, -1, [17, 25, 37, 55, 41, 61, 91], 7, 2, 11),
        ("5n+1 cycle {13,33,83}", 5, 1, [13, 33, 83], 3, 1, 7),
        ("5n+1 cycle {17,43,27}", 5, 1, [17, 43, 27], 3, 2, 7),
    ]
    pc4_ok = True
    for label, q, d, seq, exp_K, exp_m, exp_S in witness_tests:
        r = verify_explicit_cycle(q, d, seq)
        ok = r["valid"] and r["K"] == exp_K and r["S"] == exp_S
        pc4_ok &= ok
        print(f"  PC-4 {label}: {'PASS' if ok else 'FAIL'} (K={r.get('K')}, S={r.get('S')}, m={r.get('m_minima')})")
    all_ok &= pc4_ok

    valid_tree = [
        {"prefix": [1, 1, 3], "reason": "leaf"},
        {"prefix": [1, 2, 2], "reason": "leaf"},
        {"prefix": [1, 3, 1], "reason": "leaf"},
        {"prefix": [2, 1, 2], "reason": "leaf"},
        {"prefix": [2, 2, 1], "reason": "leaf"},
        {"prefix": [3, 1, 1], "reason": "leaf"},
    ]
    pc5 = verify_parity_tree_completeness(5, 3, valid_tree)
    print(f"PC-5 Complete parity tree (K=3, S=5): {'PASS' if pc5['valid'] else 'FAIL'} "
          f"(covered {pc5['covered']}/{pc5['total_compositions']})")
    all_ok &= pc5["valid"]

    print("\n[HOSTILE NEGATIVE CONTROLS -- MUST ALL BE REJECTED]")
    q23, p23 = 137528045312, 217976794617
    f64_lam = p23 * math.log(2.0) - q23 * math.log(3.0)
    nc1 = verify_float64_log2_3_audit(q23, p23, f64_lam)
    nc1_rejected = not nc1["valid"]
    print(f"NC-1 Float64 cancellation cheat at q_23: {'REJECTED (PASS)' if nc1_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc1_rejected

    dropped_tree = [
        {"prefix": [1, 1, 3], "reason": "leaf"},
        {"prefix": [1, 2, 2], "reason": "leaf"},
        {"prefix": [1, 3, 1], "reason": "leaf"},
        {"prefix": [2, 1, 2], "reason": "leaf"},
        {"prefix": [3, 1, 1], "reason": "leaf"},
    ]
    nc2 = verify_parity_tree_completeness(5, 3, dropped_tree)
    nc2_rejected = not nc2["valid"]
    print(f"NC-2 Dropped parity-vector branch (5/6 leaves): {'REJECTED (PASS)' if nc2_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc2_rejected

    nc3 = verify_claimed_m_cycle_bound_against_witnesses(
        q=3, d=-1, claimed_max_m=2, n_min=10,
        witnesses=[[1], [5, 7], [17, 25, 37, 55, 41, 61, 91]],
    )
    nc3_rejected = not nc3["valid"]
    print(f"NC-3 Overclaimed 3n-1 bound vs -17 cycle: {'REJECTED (PASS)' if nc3_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc3_rejected

    nc4 = verify_eliahou_bound(2 ** 71, 217976794617, 137528045312)
    nc4_rejected = not nc4["valid"]
    print(f"NC-4 Overclaimed Eliahou bound at 2^71: {'REJECTED (PASS)' if nc4_rejected else 'MISSED (FAIL)'}")
    all_ok &= nc4_rejected

    print("\n" + "=" * 72)
    print(f"OVERALL SELF-TEST VERDICT: {'PASS' if all_ok else 'FAIL'}")
    print("=" * 72)
    return 0 if all_ok else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Patched Rigorous Collatz Cycle Verifier")
    parser.add_argument("--self-test", action="store_true", help="Run positive and hostile negative controls")
    parser.add_argument("--verify-eliahou", nargs=3, type=int, metavar=("N_MIN_POW2", "MIN_S", "MIN_K"))
    parser.add_argument("--prec", type=int, default=DEFAULT_PREC)
    args = parser.parse_args()

    if args.self_test:
        return run_self_test()
    if args.verify_eliahou:
        pow2, min_s, min_k = args.verify_eliahou
        res = verify_eliahou_bound(1 << pow2, min_s, min_k, args.prec)
        print(json.dumps(res, indent=2))
        return 0 if res["valid"] else 1
    parser.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
