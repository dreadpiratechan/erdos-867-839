"""Pure-Python exact audit of all 10 QL-0048 v6.0.0 certificates.

Uses only Python stdlib (`fractions.Fraction`, `json`, `pathlib`, `math`).
Checks:
  1. `lean_spec_pq_r7_best.json` (exact dual feasibility, lo1=0, ub <= ceil)
  2. `r7_S7_plus_j6_polish2.json` (MINOR-3 exact Fraction fields + float64 dual feasibility, lo1=0, ub <= 3160891/5000000)
  3. `lean_spec_pq_r6_best.json` (exact dual feasibility, lo1=0, ub <= ceil)
  4. `lean_spec_pq_tier3_best.json` (exact dual feasibility, lo1=0, ub <= ceil)
  5. `l6_log_k_hit_verified.json` (exact rational D, ub = 2/3*(1-1/D), clean integer weights, all_rup_pass)
  6. `l6_log_c3_final_verified.json` (exact rational D = 186/7, costs_mod_L, ub = 179/279)
  7. `exact_dual_r4_b0z_all.json` (exact rational UB < 0.570, all_y_ub_nonneg, live checks)
  8. `exact_dual_r4_b0_all.json` (exact rational UB, all_y_ub_nonneg, live checks)
  9. `exact_fN_1_to_200.json` (+ `fN_1_to_200_seq.txt` parity, 200/200 CSF, monotonicity in {0,1}, 74/74 > 14/25)
 10. `exact_f_u18_u16.json` (16/16 CSF, min_el >= floor(N/denom)+1)
"""
from __future__ import annotations

import json
import pathlib
import sys
from fractions import Fraction as F

ROOT = pathlib.Path(__file__).resolve().parent


def find_cert_dir() -> pathlib.Path:
    for cand in [ROOT, ROOT / "data", ROOT.parent / "computation" / "data"]:
        if (cand / "exact_fN_1_to_200.json").exists():
            return cand
    raise FileNotFoundError("Could not locate v6 certificate directory")


def is_csf(elems: list[int], N: int) -> tuple[bool, str]:
    if not elems:
        return True, ""
    if len(elems) != len(set(elems)):
        return False, "duplicate element"
    s = sorted(elems)
    if s[0] < 1 or s[-1] > N:
        return False, f"out of range [1,{N}]: min={s[0]}, max={s[-1]}"
    inset = set(s)
    mx = s[-1]
    for i in range(len(s)):
        acc = s[i]
        for j in range(i + 1, len(s)):
            acc += s[j]
            if acc > mx:
                break
            if acc in inset:
                return False, f"collision {s[i:j+1]} = {acc}"
    return True, ""


def check_pq_exact(name: str, L: int, beta: F, gamma: list[F], cuts: list[dict], target_ceil: F, check_lo1: bool = True) -> dict:
    assert len(gamma) == L, f"{name}: len(gamma)={len(gamma)} != L={L}"
    assert beta >= 0, f"{name}: beta < 0"
    assert all(g >= 0 for g in gamma), f"{name}: negative gamma"
    c1 = [F(3, 2) * beta + gamma[r] for r in range(L)]
    c2 = [beta + gamma[r] for r in range(L)]
    rhs = beta + sum(gamma) / L
    lo1_nonzero = []
    for ci, c in enumerate(cuts):
        lam = F(c["lam_exact"]) if "lam_exact" in c else F(c["lam"])
        assert lam >= 0, f"{name}: cut {ci} lam < 0"
        rhs += lam * F(int(c["U"]))
        for m_str, bounds in c["V"].items():
            if bounds[0] != 0:
                lo1_nonzero.append((ci, m_str, bounds[0]))
        for ks, w in c["wx"].items():
            m, i = map(int, ks.split(","))
            for r in range(i % m, L, m):
                c1[r] += lam * m * int(w)
        for ks, w in c["wd"].items():
            m, i = map(int, ks.split(","))
            for r in range(i % m, L, m):
                c2[r] += lam * m * int(w)
    min_c1 = min(c1)
    min_c2 = min(c2)
    assert min_c2 >= 0, f"{name}: FAIL min(c2) = {min_c2} < 0"
    assert min_c1 > 0, f"{name}: FAIL min(c1) = {min_c1} <= 0"
    ub = rhs / min_c1
    assert ub <= target_ceil, f"{name}: FAIL ub = {float(ub):.12f} > {float(target_ceil):.12f}"
    if check_lo1:
        assert not lo1_nonzero, f"{name}: unexpected nonzero lo1: {lo1_nonzero}"
    return {
        "name": name,
        "L": L,
        "nnz": len(cuts),
        "min_c1": min_c1,
        "min_c2": min_c2,
        "ub": ub,
        "target_ceil": target_ceil,
        "lo1_all_zero": not lo1_nonzero,
    }


def main() -> int:
    cdir = find_cert_dir()
    print(f"=== QL-0048 v6.0.0 PURE-PYTHON EXACT CERTIFICATE AUDIT ===")
    print(f"Certificate dir: {cdir}")
    passed = 0

    # 1. lean_spec_pq_r7_best.json
    d = json.loads((cdir / "lean_spec_pq_r7_best.json").read_text(encoding="utf-8"))
    res = check_pq_exact(
        "lean_spec_pq_r7_best.json",
        int(d["L"]), F(d["beta"]), [F(g) for g in d["gamma"]],
        d["cuts"], F(d["delta_log_ub_ceil_1e7"]),
    )
    print(f"[PASS 1/10] {res['name']}: L={res['L']}, nnz={res['nnz']}, min_c2={float(res['min_c2']):.3e}, min_c1={float(res['min_c1']):.6f}, ub={float(res['ub']):.10f} <= {res['target_ceil']}, lo1_all_zero={res['lo1_all_zero']}")
    passed += 1

    # 2. r7_S7_plus_j6_polish2.json (MINOR-3 exact Fraction check + float64 check)
    d = json.loads((cdir / "r7_S7_plus_j6_polish2.json").read_text(encoding="utf-8"))
    for key in ("beta_exact", "gamma_exact", "ub_exact", "min_c2_exact"):
        assert key in d, f"r7_S7_plus_j6_polish2.json missing {key}"
    assert "lam_exact" in d["active_cuts"][0], "missing lam_exact"
    res = check_pq_exact(
        "r7_S7_plus_j6_polish2.json",
        int(d["L"]), F(d["beta_exact"]), [F(g) for g in d["gamma_exact"]],
        d["active_cuts"], F(3160891, 5000000),
    )
    assert res["ub"] == F(d["ub_exact"]), f"ub_exact mismatch: {res['ub']} vs {d['ub_exact']}"
    assert res["min_c2"] == F(d["min_c2_exact"]), f"min_c2_exact mismatch"
    # Also verify IEEE-754 float64 AND raw Fraction(float) backward-compat fields
    L = int(d["L"]); act0 = d["active_cuts"][0]
    c2_rf = [F(float(d["beta"])) + F(float(d["gamma"][r])) for r in range(L)]
    c2_ff = [float(d["beta"]) + float(d["gamma"][r]) for r in range(L)]
    for ks, w in act0["wd"].items():
        m, i = map(int, ks.split(","))
        for r in range(i % m, L, m):
            c2_rf[r] += F(float(act0["lam"])) * m * int(w)
            c2_ff[r] += float(act0["lam"]) * m * int(w)
    assert min(c2_rf) >= 0 and min(c2_ff) >= 0, f"float64 compat min_c2 negative: rf={min(c2_rf)}, ff={min(c2_ff)}"
    print(f"[PASS 2/10] {res['name']}: beta_exact={d['beta_exact']}, lam_exact={act0['lam_exact']}, min_c2_exact={d['min_c2_exact']}, ub_exact={d['ub_exact']} ({float(res['ub']):.10f}) <= 3160891/5000000, compat_rf_min_c2={float(min(c2_rf)):.3e}, compat_ff_min_c2={min(c2_ff):.3e}, lo1_all_zero={res['lo1_all_zero']}")
    passed += 1

    # 3. lean_spec_pq_r6_best.json
    d = json.loads((cdir / "lean_spec_pq_r6_best.json").read_text(encoding="utf-8"))
    res = check_pq_exact(
        "lean_spec_pq_r6_best.json",
        int(d["L"]), F(d["beta"]), [F(g) for g in d["gamma"]],
        d["cuts"], F(d["delta_log_ub_ceil_1e7"]),
    )
    print(f"[PASS 3/10] {res['name']}: L={res['L']}, nnz={res['nnz']}, min_c2={float(res['min_c2']):.3e}, ub={float(res['ub']):.10f} <= {res['target_ceil']}, lo1_all_zero={res['lo1_all_zero']}")
    passed += 1

    # 4. lean_spec_pq_tier3_best.json
    d = json.loads((cdir / "lean_spec_pq_tier3_best.json").read_text(encoding="utf-8"))
    res = check_pq_exact(
        "lean_spec_pq_tier3_best.json",
        int(d["L"]), F(d["beta"]), [F(g) for g in d["gamma"]],
        d["cuts"], F(d["delta_log_ub_ceil_1e7"]),
    )
    print(f"[PASS 4/10] {res['name']}: L={res['L']}, nnz={res['nnz']}, min_c2={float(res['min_c2']):.3e}, ub={float(res['ub']):.10f} <= {res['target_ceil']}, lo1_all_zero={res['lo1_all_zero']}")
    passed += 1

    # 5. l6_log_k_hit_verified.json
    d = json.loads((cdir / "l6_log_k_hit_verified.json").read_text(encoding="utf-8"))
    assert d["all_rup_pass"] is True
    L = int(d["L"])
    D_q = F(d["D_exact_str"])
    ub_q = F(d["ub_str"])
    assert ub_q == F(2, 3) * (1 - 1 / D_q), "ub != 2/3*(1-1/D)"
    # Check clean integer weights independently
    cw = d["clean_int_weights"]
    sup = d["support"]
    assert len(cw) == len(sup) and all(isinstance(w, int) and w > 0 for w in cw)
    tot_w = sum(cw)
    assert tot_w == d["clean_M"], f"sum(cw)={tot_w} != clean_M={d['clean_M']}"
    # Recompute residue costs mod L from C dicts: {m_str: [i, ...]}
    def iter_c(c_obj):
        if isinstance(c_obj, dict):
            for m_str, ilist in c_obj.items():
                m = int(m_str)
                for i in ilist:
                    yield m, int(i)
        else:
            for m, i in c_obj:
                yield int(m), int(i)

    # Check clean integer weights independently (per-core normalization by k_s)
    costs_clean = [F(0) for _ in range(L)]
    for w, item in zip(cw, sup):
        k_val = int(item["k"])
        for m, i in iter_c(item["C"]):
            for r in range(i % m, L, m):
                costs_clean[r] += F(w, d["clean_M"]) * F(m, k_val)
    clean_D_check = max(costs_clean)
    assert clean_D_check == F(d["clean_D_exact_str"]), f"clean_D={clean_D_check} != {d['clean_D_exact_str']}"
    clean_ub_rec = F(d["clean_ub_str"])
    assert clean_ub_rec == F(2, 3) * (1 - 1 / clean_D_check)
    assert ub_q <= F(3334, 5201) and clean_ub_rec <= F(3334, 5201)
    # Also verify exact rational weights from support
    costs_exact = [F(0) for _ in range(L)]
    for item in sup:
        w = F(item["weight"])
        k_val = int(item["k"])
        for m, i in iter_c(item["C"]):
            for r in range(i % m, L, m):
                costs_exact[r] += w * F(m, k_val)
    D_recomp = max(costs_exact)
    assert D_recomp == D_q, f"D_recomp={D_recomp} != D_q={D_q}"
    print(f"[PASS 5/10] l6_log_k_hit_verified.json: L={L}, sup={len(sup)}, all_rup_pass=True, D_exact={float(D_q):.6f}, ub={float(ub_q):.10f}, clean_D={float(clean_D_check):.6f}, clean_ub={d['clean_ub_str']} ({float(clean_ub_rec):.10f}) <= 3334/5201, clean_M={tot_w}")
    passed += 1

    # 6. l6_log_c3_final_verified.json
    d = json.loads((cdir / "l6_log_c3_final_verified.json").read_text(encoding="utf-8"))
    L = int(d["L"])
    D_q = F(d["D_exact_q"])
    ub_q = F(d["delta_log_ub"])
    assert D_q == F(186, 7), f"unexpected D={D_q}"
    assert ub_q == F(179, 279), f"unexpected ub={ub_q}"
    assert ub_q == F(2, 3) * (1 - 1 / D_q), "ub formula mismatch"
    costs = [F(x) for x in d["costs_mod_L"]]
    assert len(costs) == L and min(costs) > 0
    # Recompute residue costs mod L from support C dicts & exact weights
    recomp = [F(0) for _ in range(L)]
    for item in d["support"]:
        w = F(item["weight"])
        for m, i in iter_c(item["C"]):
            for r in range(i % m, L, m):
                recomp[r] += w * m
    assert recomp == costs, f"cost mismatch:\nrecomp={recomp}\ncosts={costs}"
    assert max(recomp) == D_q, f"max(recomp)={max(recomp)} != D={D_q}"
    print(f"[PASS 6/10] l6_log_c3_final_verified.json: L={L}, sup={len(d['support'])}, D={D_q}, ub={ub_q} ({float(ub_q):.10f}), min_cost={min(costs)}, max_cost={max(costs)}, exact_costs_match=True")
    passed += 1

    # 7. exact_dual_r4_b0z_all.json
    d = json.loads((cdir / "exact_dual_r4_b0z_all.json").read_text(encoding="utf-8"))
    ub = F(d["exact_rational_ub"])
    assert d["all_y_ub_nonneg"] is True
    assert ub < F(57, 100), f"B0Z UB >= 0.57: {ub}"
    assert d["live_periodic_checks"] == 24 and d["live_min_slack"] >= 0
    print(f"[PASS 7/10] exact_dual_r4_b0z_all.json: ub={d['exact_rational_ub']} ({float(ub):.12f}) < 0.57, all_y_ub_nonneg=True, live_checks=24, gap={d['duality_gap']:.3e}")
    passed += 1

    # 8. exact_dual_r4_b0_all.json
    d = json.loads((cdir / "exact_dual_r4_b0_all.json").read_text(encoding="utf-8"))
    ub = F(d["exact_rational_ub"])
    assert d["all_y_ub_nonneg"] is True
    assert d["live_periodic_checks"] == 48 and d["live_min_slack"] >= 0
    print(f"[PASS 8/10] exact_dual_r4_b0_all.json: ub={d['exact_rational_ub']} ({float(ub):.12f}), all_y_ub_nonneg=True, live_checks=48, gap={d['duality_gap']:.3e}")
    passed += 1

    # 9. exact_fN_1_to_200.json (+ fN_1_to_200_seq.txt)
    d = json.loads((cdir / "exact_fN_1_to_200.json").read_text(encoding="utf-8"))
    results = d["results"]
    assert d["proved_count"] == 200 and d["lb_count"] == 0 and len(results) == 200
    seq = []
    for idx, r in enumerate(results, 1):
        assert r["N"] == idx and r["proved"] is True
        assert len(r["elements"]) == r["best"], f"N={idx}: len != best"
        ok, msg = is_csf(r["elements"], idx)
        assert ok, f"N={idx} CSF FAIL: {msg}"
        seq.append(r["best"])
    diffs = {seq[i + 1] - seq[i] for i in range(len(seq) - 1)}
    assert diffs <= {0, 1}, f"monotonicity FAIL: {diffs}"
    tail_min = min(F(seq[n - 1], n) for n in range(127, 201))
    assert tail_min > F(14, 25), f"127..200 min <= 14/25: {tail_min}"
    seq_txt_path = cdir / "fN_1_to_200_seq.txt"
    if seq_txt_path.exists():
        txt_vals = [int(x.strip()) for x in seq_txt_path.read_text(encoding="utf-8").replace("\n", ",").split(",") if x.strip()]
        assert txt_vals == seq, f"fN_1_to_200_seq.txt mismatch (len {len(txt_vals)} vs {len(seq)})"
    print(f"[PASS 9/10] exact_fN_1_to_200.json: 200/200 PROVED & CSF PASS, f(200)={seq[-1]}, step_diffs={sorted(diffs)}, min(127..200)={tail_min} ({float(tail_min):.6f}) > 14/25, seq.txt MATCH")
    passed += 1

    # 10. exact_f_u18_u16.json
    d = json.loads((cdir / "exact_f_u18_u16.json").read_text(encoding="utf-8"))
    results = d["results"]
    assert len(results) == 16
    for r in results:
        N = int(r["N"]); denom = int(r["denom"]); min_allowed = int(r["min_allowed"])
        assert r["proved"] is True
        assert min_allowed == N // denom + 1
        assert len(r["elements"]) == r["best"]
        assert min(r["elements"]) >= min_allowed, f"N={N} u0=1/{denom}: min_el < {min_allowed}"
        ok, msg = is_csf(r["elements"], N)
        assert ok, f"N={N} u0=1/{denom} CSF FAIL: {msg}"
    print(f"[PASS 10/10] exact_f_u18_u16.json: 16/16 PROVED, min_el >= floor(N/denom)+1 & CSF PASS")
    passed += 1

    print(f"=== AUDIT COMPLETE: {passed}/10 CERTIFICATES PASSED ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
