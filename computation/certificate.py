"""Erdos #867 - finite certificate for the cell construction (pure Python, exact integer / Fraction arithmetic).

Given the residue table (data/construction_G*_Q*.json) this checks the two finite facts the proof needs and prints the
exact density delta of the construction:

  (C0) every element of every cell is >= c0*w, and j*c0 >= G for j > J, so windows have <= J elements;
  (C1) CONSISTENCY: for every emitter cell c (c0 <= c < G/2, E_c nonempty), every j in 2..J and every cell k with
       j*c <= k <= j*c+j-1 that is an emitter cell: E_k is disjoint from S(E_c, j), where S(E_c, j) is the set of
       residues mod Q of the sums of j cyclically consecutive elements of E_c (unwrapped, i.e. the residues of the
       sums of j consecutive integers of the periodic set {n : n mod Q in E_c});
  (C3) DENSITY: delta = (1/G) * ( sum_c |E_c|/Q + sum_{k >= G/2} (1 - |F_k|/P) ), where P = Q*lcm(2..J) and F_k is the
       union over j of the lifts to Z/P of T_j(E_{k//j}) in Z/(jQ) (T_j = set of unwrapped j-window sums mod jQ).

Usage: py certificate.py data/construction_G240_Q24.json
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import gcd


def lcm(a, b):
    return a * b // gcd(a, b)


def window_sums_mod(els, Q, j, modulus):
    """residues mod `modulus` of sums of j cyclically consecutive elements of the periodic set {n: n mod Q in els},
    unwrapped (the element after the last one of a period is els[0] + Q, etc.)."""
    p = len(els)
    out = set()
    for s in range(p):
        tot = 0
        for t in range(j):
            idx = s + t
            tot += els[idx % p] + Q * (idx // p)
        out.add(tot % modulus)
    return out


def main(path):
    return compute(path)["delta"]


def compute(path):
    """Run the checks, print the report, and return the data as a dict (used by main() and by the README generator)."""
    d = json.load(open(path))
    G, Q, c0 = d["G"], d["Q"], d["c0"]
    E = {}
    for a, b, res in d["bands"]:
        assert 0 <= a <= b < G // 2 and all(0 <= r < Q for r in res)
        for c in range(a, b + 1):
            assert c not in E, "overlapping bands"
            E[c] = sorted(set(res))
    assert sorted(E) == list(range(c0, G // 2)), "table must cover every emitter cell c0..G/2-1 exactly once"
    assert G % 2 == 0
    # J = largest window length that can have sum <= N: j elements all >= c0*w and distinct => sum > j*c0*w >= G*w = N when j*c0 >= G
    J = max(j for j in range(2, G + 1) if j * c0 < G)
    print(f"G={G} Q={Q} c0={c0}  J={J} (windows with more than {J} elements have sum > N)")
    P = Q
    for j in range(2, J + 1):
        P = lcm(P, j * Q)
    print("P =", P)

    # (C1) consistency of emitter receivers
    n_checked = 0
    for c in range(c0, G // 2):
        if not E[c]:
            continue
        for j in range(2, J + 1):
            S = window_sums_mod(E[c], Q, j, Q)
            for k in range(j * c, j * c + j):
                if k < G // 2 and k >= c0 and E[k]:
                    bad = S & set(E[k])
                    assert not bad, f"C1 FAILS: c={c} j={j} k={k} common residues {sorted(bad)}"
                    n_checked += 1
    print(f"(C1) OK: {n_checked} (source cell, j, receiver emitter cell) triples checked, all disjoint")

    # (C3) exact density
    emit = sum(Fraction(len(E[c]), Q) for c in range(c0, G // 2))
    top = Fraction(0)
    for k in range(G // 2, G):
        F = set()
        for j in range(2, J + 1):
            c = k // j
            if c < c0 or not E.get(c):
                continue
            T = window_sums_mod(E[c], Q, j, j * Q)
            for r in T:
                F.update(range(r, P, j * Q))
        top += 1 - Fraction(len(F), P)
    delta = (emit + top) / G
    print(f"emitter mass = {emit}   top mass = {top}   delta = {delta} = {float(delta):.9f}")
    print(f"13/24 = {float(Fraction(13, 24)):.9f};  delta - 13/24 = {delta - Fraction(13, 24)}")
    return {"delta": delta, "emit": emit, "top": top, "n_c1": n_checked, "G": G, "Q": Q, "c0": c0, "J": J, "P": P, "E": E}


if __name__ == "__main__":
    main(sys.argv[1])
