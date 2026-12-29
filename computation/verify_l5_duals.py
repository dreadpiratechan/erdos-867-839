"""Standalone pure-stdlib (`fractions.Fraction`) weak-duality verifier for Level-5 de Bruijn dual JSONs.

Supports:
  - exact_dual_round7_lean_targets.json (j = 2, 3 order-2/3 flows)
  - negative controls via `--tamper-slack` (flips one dual variable to confirm rejection!)

ZERO numpy, ZERO scipy, ZERO float64 arithmetic.
"""
from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction
from typing import Dict, List, Tuple


def layout_dims(G: int, M: int, c0: int):
    half = G // 2
    nEc = half - c0
    nFc = G - half
    offF = nEc * M
    offZ = offF + nFc * M
    offW = offZ + nEc * M * M
    nv = offW + nEc * M * M * M
    return half, nEc, nFc, offF, offZ, offW, nv


def min_step(r0: int, r1: int, M: int) -> int:
    return (r1 + M - r0 % M - 1) % M + 1


def build_tags(G: int, M: int, c0: int, j_max: int) -> Tuple[List[tuple], List[tuple]]:
    half = G // 2
    e_cells = list(range(c0, half))
    eq_tags = []
    for c in e_cells:
        for r0 in range(M):
            eq_tags.append(("flowZOut", c, r0))
            eq_tags.append(("flowZIn", c, r0))
    for c in e_cells:
        for r0 in range(M):
            for r1 in range(M):
                eq_tags.append(("flowWOut", c, r0, r1))
                eq_tags.append(("flowWIn", c, r0, r1))
    ub_tags = [("step", c) for c in e_cells]
    for c in e_cells:
        if 2 * (c + 1) <= G:
            ub_tags.extend(("j2Res", c, s) for s in range(M))
    for c in e_cells:
        if 3 * (c + 1) <= G:
            ub_tags.extend(("j3Res", c, s) for s in range(M))
    for j in range(2, j_max + 1):
        for c in e_cells:
            if j * (c + 1) <= G:
                ub_tags.append(("aggJ", j, c))
    return eq_tags, ub_tags


def row_terms_rhs(G: int, M: int, c0: int, tag: tuple) -> Tuple[List[Tuple[int, int]], Fraction]:
    half, nEc, nFc, offF, offZ, offW, _ = layout_dims(G, M, c0)
    ie = lambda c, r: (c - c0) * M + r
    if_ = lambda c, s: offF + (c - half) * M + s
    iz = lambda c, r0, r1: offZ + ((c - c0) * M + r0) * M + r1
    iw = lambda c, r0, r1, r2: offW + (((c - c0) * M + r0) * M + r1) * M + r2
    k = tag[0]
    if k == "flowZOut":
        return [(ie(tag[1], tag[2]), -1)] + [(iz(tag[1], tag[2], r1), 1) for r1 in range(M)], Fraction(0)
    if k == "flowZIn":
        return [(ie(tag[1], tag[2]), -1)] + [(iz(tag[1], r0, tag[2]), 1) for r0 in range(M)], Fraction(0)
    if k == "flowWOut":
        return [(iz(tag[1], tag[2], tag[3]), -1)] + [(iw(tag[1], tag[2], tag[3], r2), 1) for r2 in range(M)], Fraction(0)
    if k == "flowWIn":
        return [(iz(tag[1], tag[2], tag[3]), -1)] + [(iw(tag[1], r0, tag[2], tag[3]), 1) for r0 in range(M)], Fraction(0)
    if k == "step":
        return [(iz(tag[1], r0, r1), min_step(r0, r1, M)) for r0 in range(M) for r1 in range(M)], Fraction(1, G)
    if k == "j2Res":
        _, c, s = tag
        out = [(iz(c, r0, (s + M - r0) % M), 1) for r0 in range(M)]
        cl = 0
        for dt in range(2):
            t = 2 * c + dt
            if t < half:
                cl += 1
                if c0 <= t:
                    out.append((ie(t, s), 1))
            else:
                out.append((if_(t, s), -1))
        return out, Fraction(cl, G * M)
    if k == "j3Res":
        _, c, s = tag
        out = [(iw(c, r0, r1, (s + 2 * M - r0 - r1) % M), 1) for r0 in range(M) for r1 in range(M)]
        cl = 0
        for dt in range(3):
            t = 3 * c + dt
            if t < half:
                cl += 1
                if c0 <= t:
                    out.append((ie(t, s), 1))
            else:
                out.append((if_(t, s), -1))
        return out, Fraction(cl, G * M)
    if k == "aggJ":
        _, j, c = tag
        out = [(ie(c, r), 1) for r in range(M)]
        cl = 0
        for dt in range(j):
            t = j * c + dt
            if t < half:
                cl += 1
                if c0 <= t:
                    out.extend((ie(t, r), 1) for r in range(M))
            else:
                out.extend((if_(t, s), -1) for s in range(M))
        return out, Fraction(cl, G)
    raise ValueError(f"Unknown tag: {tag}")


def verify_cert(cert: dict, tamper: bool = False) -> Tuple[bool, str]:
    G, M = cert["G"], cert["M"]
    u_min = Fraction(cert["u_min"])
    if (u_min * G).denominator != 1:
        return False, "u_min * G not integer"
    c0 = int(u_min * G)
    eq_tags, ub_tags = build_tags(G, M, c0, cert["kw"]["j_max"])
    if len(eq_tags) != cert["n_eq"] or len(ub_tags) != cert["n_ub"]:
        return False, "tag count mismatch"
    half, nEc, nFc, offF, _, _, nv = layout_dims(G, M, c0)
    slack = [Fraction(0)] * nv
    for dc in range(nEc):
        for r in range(M):
            slack[dc * M + r] = Fraction(-1)
    for dc in range(nFc):
        for s in range(M):
            slack[offF + dc * M + s] = Fraction(1)
    obj = Fraction(1, 2)
    for i, (idx, val_s) in enumerate(cert["y_eq_sparse"]):
        y = Fraction(val_s) * G
        if tamper and i == 0:
            y += Fraction(1, 10)
        terms, rhs = row_terms_rhs(G, M, c0, eq_tags[idx])
        for k, a in terms:
            slack[k] += y * a
        obj += y * rhs
    for idx, val_s in cert["y_ub_sparse"]:
        y = Fraction(val_s) * G
        if y < 0:
            return False, f"negative y_ub at {idx}"
        terms, rhs = row_terms_rhs(G, M, c0, ub_tags[idx])
        for k, a in terms:
            slack[k] += y * a
        obj += y * rhs
    for idx, val_s in cert["w_ub_sparse"]:
        w = Fraction(val_s) * G
        if w < 0:
            return False, f"negative w_ub at {idx}"
        slack[idx] += w
        obj += w * Fraction(1, G * M)
    min_s = min(slack)
    if min_s < 0:
        return False, f"negative dual slack: {float(min_s):.3e}"
    target = Fraction(cert["exact_rational_ub"])
    if obj > target:
        return False, f"dual obj {obj} > target {target}"
    return True, f"PASS obj={obj} ({float(obj):.10f}) min_slack={float(min_s):.3e}"


def main() -> int:
    path = pathlib.Path(sys.argv[1])
    tamper = "--tamper-slack" in sys.argv
    data = json.loads(path.read_text(encoding="utf-8"))
    ok_all = True
    for cert in data["certificates"]:
        ok, msg = verify_cert(cert, tamper=tamper)
        print(f"  {cert['label']}: {msg}")
        ok_all = ok_all and ok
        if tamper:
            break
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
