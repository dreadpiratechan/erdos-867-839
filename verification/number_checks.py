"""Cross-check exact numerical constants across data, Lean, docs, and manuscript."""
from __future__ import annotations

import json
import math
import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent


def lev(M: int, h: int, r: int) -> int:
    v = 0
    for _ in range(r):
        v = M * (h + v)
    return v


def main() -> int:
    checks = []

    def check(name: str, ok: bool, detail: str = ""):
        checks.append((name, ok, detail))
        status = "PASS" if ok else "FAIL"
        print(f"  [{status}] {name}" + (f" ({detail})" if detail else ""))

    # 1. Exact c15d JSON numbers
    c15d = json.loads((ROOT / "computation/data/construction_G120_Q144_c15d.json").read_text(encoding="utf-8"))
    G, Q, c0 = c15d["G"], c15d["Q"], c15d["c0"]
    H = G // 2
    J = (G - 1) // c0
    P = Q
    for j in range(2, J + 1):
        P = math.lcm(P, j * Q)
    m = P // Q
    S1 = sum((hi - lo + 1) * len(res) for lo, hi, res in c15d["bands"])
    S2 = 1024224
    D = m * S1 + H * P - S2
    K = lev((J + 1) ** 2, 2 * H, 3)
    C = D + K
    delta = Fraction(D, 2 * H * P)

    check("c15d_grid", (G, H, c0, Q, J, P, m) == (120, 60, 15, 144, 7, 60480, 420), f"{G},{H},{c0},{Q},{J},{P},{m}")
    check("c15d_S1", S1 == 3306, f"S1={S1}")
    check("c15d_D", D == 3993096, f"D={D}")
    check("c15d_K_N5", K == 31956480, f"K={K}")
    check("c15d_C", C == 35949576, f"C={C}")
    check("c15d_delta", delta == Fraction(166379, 302400), f"{delta}")
    check("c15d_gcd_1", math.gcd(166379, 302400) == 1)
    check("diff_11_20", delta - Fraction(11, 20) == Fraction(59, 302400))
    check("diff_13_24", delta - Fraction(13, 24) == Fraction(2579, 302400))
    check("diff_19_36", delta - Fraction(19, 36) == Fraction(6779, 302400))
    check("diff_ameztoy", delta - Fraction(1061819, 1935360) == Fraction(5011, 3225600))
    check("diff_lores", delta - Fraction(1380992183, 2508226560) == Fraction(-4891027, 12541132800))

    # 2. Structural JSON overlap saving check
    sfile = ROOT / "computation/analysis/structure_c15d.json"
    if sfile.exists():
        sj = json.loads(sfile.read_text(encoding="utf-8"))
        check("structure_delta", Fraction(sj["delta"]) == delta)
        check("structure_overlap_gain", Fraction(sj["top_overlap_gain_over_total"]) == Fraction(262, 1575), sj["top_overlap_gain_over_total"])

    # 3. Lean statements match exact constants
    p867 = (ROOT / "lean/Erdos/Proofs/P0867Q144d.lean").read_text(encoding="utf-8")
    p839 = (ROOT / "lean/Erdos/Proofs/P0839Q144d.lean").read_text(encoding="utf-8")
    upin = (ROOT / "verification/generated/UpstreamPin.lean").read_text(encoding="utf-8")
    for label, txt, needles in [
        ("P0867Q144d.lean", p867, ["166379 / 302400", "1024224", "3993096", "3306"]),
        ("P0839Q144d.lean", p839, ["166379 / 302400", "1024224", "3993096", "3306"]),
        ("UpstreamPin.lean", upin, ["166379 / 302400", "302400 / 59", "302400 / 15179", "eaef1164e46409d504791834b49da8428f8b0db0"]),
    ]:
        missing = [n for n in needles if n not in txt]
        check(f"lean_constants_{label}", not missing, f"missing={missing}")

    # 4. Docs & manuscript consistency
    for rel, needles in [
        ("docs/NOVELTY_AND_PRIORITY.md", ["166379/302400", "1380992183/2508226560", "1061819/1935360", "35949576", "A403276"]),
        ("manuscript/main.tex", ["166379/302400", "3{,}993{,}096", "31{,}956{,}480", "35{,}949{,}576", "262/1575", "1380992183/2508226560", "1061819/1935360", "A403276", "eaef1164e46409d504791834b49da8428f8b0db0"]),
    ]:
        p = ROOT / rel
        if p.exists():
            txt = p.read_text(encoding="utf-8")
            missing = [n for n in needles if n not in txt]
            check(f"text_constants_{p.name}", not missing, f"missing={missing}")

    # 5. OEIS terms check if present in docs
    oeis_doc = (ROOT / "docs/OEIS_ASSESSMENT.md").read_text(encoding="utf-8")
    check("oeis_A403276_doc", "A403276" in oeis_doc and "1,2,2,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,12,12,12,13,14,14,15,15,16,17,17,17,18,19,20,20,21,22,22,23,24" in oeis_doc)

    failed = [c for c in checks if not c[1]]
    print(f"\nNUMBER CHECKS: {len(checks) - len(failed)}/{len(checks)} passed.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
