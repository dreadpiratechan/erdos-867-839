"""Generate tighter pure-Lean Level-5 unrestricted upper bounds from exact_dual_round7_lean_targets.json."""
from __future__ import annotations

import json
import sys

sys.path.insert(0, r"<REPO>/computation/v5_tools/lean_generators")
import gen_upperbound_lean as G


def main():
    by = {c["label"]: c for c in json.loads(G.SRC_JSON.read_text(encoding="utf-8"))["certificates"]}
    targets = [
        ("UpperBoundU16Tight", "Erdos867UpperU16Tight", "u16_M6_G48_j23",
         "\ntheorem strictly_below_83_144 : (1037 : ℚ) / 1800 < 83 / 144 := by norm_num\n"),
        ("UpperBoundU15Tight", "Erdos867UpperU15Tight", "u15_M6_G120_j23",
         "\ntheorem strictly_below_11_20 : (197 : ℚ) / 360 < 11 / 20 := by norm_num\n"),
        ("UpperBoundU18Tight", "Erdos867UpperU18Tight", "u18_M6_G96_j23",
         "\ntheorem strictly_below_39_64 : (1927 : ℚ) / 3168 < 39 / 64 := by norm_num\n"),
    ]
    do_emit = "--emit" in sys.argv
    for mod_name, ns_name, label, extra in targets:
        info = G.convert_cert(by[label])
        nnz = sum(1 for x in info["acc"] if x != 0)
        print(f"{label}: {info['numB']}/{info['denB']} + {info['cErr']} (G={info['G']}, M={info['M']}, depth={info['depth']}, D={info['D']}, rows={len(info['rows'])}, slack={nnz})")
        if do_emit:
            G.emit_module(mod_name, ns_name, info, extra)


if __name__ == "__main__":
    main()
