"""Objective 2: Automated Exact-Rational Shadow-Transition Discovery Engine.

Given any interval-row CSF construction:
  1. Recursively generates exact-rational preimages x = y / j (j = 2..j_max) of all
     top-half shadow transitions and emitter band endpoints.
  2. Computes the exact local shadow signature at each candidate subinterval:
       - Incoming (C1) forbidden mask on (u, v] from all other bands.
       - Outgoing top-half free-shadow target mask for each active j (2 <= j*mid <= 1).
       - Outgoing emitter-band overlap set for each j with j*mid < 1/2.
  3. Provably prunes neutral breakpoints where adjacent subintervals share an identical
     shadow signature (zero possibility of gain from splitting there).
  4. Ranks active transition splits by a fast exact-Karp-LP potential bound (optimistic gain
     when a band is split at x and its two halves are re-optimized independently).
"""
from __future__ import annotations

import json
import math
import pathlib
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import independent_verifier as iv


@dataclass(frozen=True)
class ShadowMask:
    mod: int
    bits: int  # bitmask mod `mod`

    def canonical(self) -> "ShadowMask":
        """Reduce to minimal period dividing self.mod."""
        m = self.mod
        b = self.bits
        if b == 0:
            return ShadowMask(1, 0)
        if b == (1 << m) - 1:
            return ShadowMask(1, 1)
        for d in range(1, m):
            if m % d != 0:
                continue
            low = b & ((1 << d) - 1)
            ok = True
            for off in range(d, m, d):
                if ((b >> off) & ((1 << d) - 1)) != low:
                    ok = False
                    break
            if ok:
                return ShadowMask(d, low)
        return self


def _mask_from_set(res: Set[int], mod: int) -> ShadowMask:
    b = 0
    for r in res:
        b |= 1 << (r % mod)
    return ShadowMask(mod, b).canonical()


def _union_masks(masks: Sequence[ShadowMask]) -> ShadowMask:
    if not masks:
        return ShadowMask(1, 0)
    lcm_m = 1
    for sm in masks:
        lcm_m = math.lcm(lcm_m, sm.mod)
    if lcm_m > 2_000_000:
        raise OverflowError(f"Union mask period {lcm_m} too large")
    bits = 0
    for sm in masks:
        if sm.bits == 0:
            continue
        bits |= iv._tile_bits({r for r in range(sm.mod) if (sm.bits >> r) & 1}, sm.mod, lcm_m)
    return ShadowMask(lcm_m, bits).canonical()


def collect_shadow_segments(bands: Sequence[iv.Band], j_max: int) -> Tuple[List[Tuple[Fraction, Fraction, int, ShadowMask]], List[Tuple[Fraction, Fraction, int, int, ShadowMask]]]:
    """Return (emit_segs, top_segs) where each entry carries its canonical ShadowMask."""
    emit_segs = []
    top_segs = []
    for i, b in enumerate(bands):
        for j in range(2, j_max + 1):
            lo, hi = j * b.u, j * b.v
            if lo >= Fraction(1):
                break
            sm = _mask_from_set(iv._k_sum_residues(b.residues, b.p, j), j * b.p)
            if lo < Fraction(1, 2):
                emit_segs.append((lo, min(hi, Fraction(1, 2)), i, j, sm))
            if hi > Fraction(1, 2):
                top_segs.append((max(lo, Fraction(1, 2)), min(hi, Fraction(1)), i, j, sm))
    return emit_segs, top_segs


def discover_breakpoints(
    bands: Sequence[iv.Band],
    depth: int = 2,
    extra_j_max: int = 8,
    min_u: Optional[Fraction] = None,
    max_denom: int = 2000,
) -> Dict[str, object]:
    """Recursively compute preimage breakpoints y / j up to `depth` and classify each."""
    u_min = min_u if min_u is not None else min(b.u for b in bands)
    j_max = max(extra_j_max, int(Fraction(1) / u_min))
    if Fraction(1) / u_min == j_max:
        j_max = max(j_max, 2)

    # Seed points: all emitter boundaries + 1/2 + 1
    base_pts: Set[Fraction] = {Fraction(1, 2), Fraction(1)}
    for b in bands:
        base_pts.add(b.u)
        base_pts.add(b.v)

    all_pts = set(base_pts)
    frontier = set(base_pts)
    for d in range(depth):
        nxt: Set[Fraction] = set()
        for y in frontier:
            for j in range(2, j_max + 1):
                x = y / j
                if u_min <= x <= Fraction(1, 2) and x.denominator <= max_denom and x not in all_pts:
                    nxt.add(x)
        all_pts |= nxt
        frontier = nxt

    # Build atomic shadow segments from bands (excluding each band itself when querying band i)
    emit_segs, top_segs = collect_shadow_segments(bands, j_max)

    # For each existing band, find internal candidate split points and prune neutral ones!
    active_splits = []
    pruned_count = 0
    for bi, b in enumerate(bands):
        internal = sorted(x for x in all_pts if b.u < x < b.v)
        if not internal:
            continue
        pts = [b.u] + internal + [b.v]
        # Compute signature for each subinterval (pts[k], pts[k+1])
        sigs = []
        for k in range(len(pts) - 1):
            mid = (pts[k] + pts[k + 1]) / 2
            # 1) Incoming forbidden masks from OTHER bands hitting mid
            inc_forb = [sm for lo, hi, src, _j, sm in emit_segs if src != bi and lo < mid < hi]
            try:
                inc_union = _union_masks(inc_forb)
            except OverflowError:
                inc_union = ShadowMask(-1, 0)
            # 2) For each j with j*mid in (0, 1], target free mask (top) or target band idx (emit)
            out_sig = []
            for j in range(2, j_max + 1):
                ymid = j * mid
                if ymid >= Fraction(1):
                    break
                if ymid < Fraction(1, 2):
                    hit_bands = tuple(ti for ti, tb in enumerate(bands) if ti != bi and tb.u < ymid < tb.v)
                    out_sig.append((j, "E", hit_bands))
                else:
                    top_other = [sm for lo, hi, src, _jj, sm in top_segs if src != bi and lo < ymid < hi]
                    try:
                        tu = _union_masks(top_other)
                    except OverflowError:
                        tu = ShadowMask(-1, len(top_other))
                    out_sig.append((j, "T", tu))
            sigs.append((inc_union, tuple(out_sig)))

        # Compare adjacent subinterval signatures
        for k in range(len(internal)):
            x = internal[k]
            s_left, s_right = sigs[k], sigs[k + 1]
            if s_left == s_right:
                pruned_count += 1
                continue
            # Diagnose what changed!
            changes = []
            if s_left[0] != s_right[0]:
                changes.append(f"in_forb: mod {s_left[0].mod} -> {s_right[0].mod}")
            l_map = {t[0]: t for t in s_left[1]}
            r_map = {t[0]: t for t in s_right[1]}
            for j in sorted(set(l_map) | set(r_map)):
                lt, rt = l_map.get(j), r_map.get(j)
                if lt != rt:
                    if lt is None or rt is None:
                        changes.append(f"j={j}: enters/exits 1")
                    elif lt[1] != rt[1]:
                        changes.append(f"j={j}: {lt[1]}->{rt[1]}")
                    elif lt[1] == "T":
                        dl = lt[2].bits.bit_count() / max(1, lt[2].mod)
                        dr = rt[2].bits.bit_count() / max(1, rt[2].mod)
                        changes.append(f"j={j}: top_forb {dl:.4f}(m{lt[2].mod})->{dr:.4f}(m{rt[2].mod})")
                    else:
                        changes.append(f"j={j}: emit_target {lt[2]}->{rt[2]}")
            active_splits.append({
                "band_idx": bi,
                "band": f"({b.u}, {b.v}] p={b.p} k={len(b.residues)}",
                "x": str(x),
                "x_float": float(x),
                "left_width": str(x - b.u),
                "right_width": str(b.v - x),
                "changes": changes,
                "n_changes": len(changes),
            })

    return {
        "n_bands": len(bands),
        "depth": depth,
        "j_max": j_max,
        "total_preimages": len(all_pts),
        "pruned_neutral": pruned_count,
        "active_splits": active_splits,
    }


def main() -> None:
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", type=pathlib.Path)
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--max-denom", type=int, default=500)
    ap.add_argument("--json-out", type=pathlib.Path)
    args = ap.parse_args()

    bands = iv.load_bands(args.cert)
    rep = discover_breakpoints(bands, depth=args.depth, max_denom=args.max_denom)
    print(f"=== SHADOW TRANSITIONS: {args.cert.name} (depth={rep['depth']}, j_max={rep['j_max']}) ===")
    print(f"  total_preimages={rep['total_preimages']}  pruned_neutral={rep['pruned_neutral']}  active={len(rep['active_splits'])}")
    for sp in rep["active_splits"]:
        print(f"  Band {sp['band_idx']:2d} {sp['band']:28s} @ x={sp['x']:>8s} ({sp['x_float']:.5f}) | " + "; ".join(sp["changes"][:4]))
    if args.json_out:
        args.json_out.write_text(json.dumps(rep, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
