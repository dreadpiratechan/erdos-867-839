//! Independent finite-N greedy builder, full consecutive-sum verifier,
//! and rigorous interval-covering certifier for 20*f(N) > 11*N.
//!
//! Usage:
//!   small_n_check <cert.json> <n_lo> <n_hi> <stride> [--verify-stride V] [--cover-step S]
//!
//! Modes:
//!   - Default: computes greedy A_N for N = n_lo, n_lo+stride, ..., n_hi;
//!     reports exact min/max of (rho * N - |A_N|), max deletions |T_N \ A_N|,
//!     and full consecutive-sum verification every verify_stride samples.
//!   - If `--cover-from <N_start> <N_target>` is given: rigorously certifies
//!     20 * f(N) > 11 * N for EVERY integer N in [N_start, N_target] by constructing
//!     explicit greedy sets A_M, verifying ZERO consecutive sums in every A_M, and
//!     covering [M, floor((20*|A_M| - 1) / 11)] with monotonic subset inclusion!

use std::env;
use std::fs;
use std::time::Instant;

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[derive(Clone)]
struct Row {
    un: u128,
    ud: u128,
    vn: u128,
    vd: u128,
    p: usize,
    res: Vec<usize>,
    allowed: Vec<bool>,
}

fn parse_frac(s: &str) -> (u128, u128) {
    let s = s.trim();
    if let Some((a, b)) = s.split_once('/') {
        let n: u128 = a.trim().parse().unwrap();
        let d: u128 = b.trim().parse().unwrap();
        let g = gcd_u128(n, d);
        (n / g, d / g)
    } else {
        (s.parse().unwrap(), 1)
    }
}

fn load_rows(path: &str) -> Vec<Row> {
    let text = fs::read_to_string(path).expect("read cert json");
    let mut rows = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let us = i + 1;
            let mut ue = us;
            while ue < bytes.len() && bytes[ue] != b'"' {
                ue += 1;
            }
            let u_str = &text[us..ue];
            let mut j = ue + 1;
            while j < bytes.len() && matches!(bytes[j], b' ' | b'\t' | b'\r' | b'\n' | b',') {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'"' {
                let vs = j + 1;
                let mut ve = vs;
                while ve < bytes.len() && bytes[ve] != b'"' {
                    ve += 1;
                }
                let v_str = &text[vs..ve];
                if (u_str.contains('/') || u_str.chars().all(|c| c.is_ascii_digit()))
                    && (v_str.contains('/') || v_str.chars().all(|c| c.is_ascii_digit()))
                    && !u_str.is_empty()
                    && !v_str.is_empty()
                {
                    let mut k = ve + 1;
                    while k < bytes.len() && matches!(bytes[k], b' ' | b'\t' | b'\r' | b'\n' | b',') {
                        k += 1;
                    }
                    let ps = k;
                    while k < bytes.len() && bytes[k].is_ascii_digit() {
                        k += 1;
                    }
                    if k > ps {
                        let p: usize = text[ps..k].parse().unwrap();
                        while k < bytes.len() && bytes[k] != b'[' {
                            k += 1;
                        }
                        if k < bytes.len() && bytes[k] == b'[' {
                            let rs = k + 1;
                            let mut re = rs;
                            while re < bytes.len() && bytes[re] != b']' {
                                re += 1;
                            }
                            let mut res = Vec::new();
                            for tok in text[rs..re].split(',') {
                                let t = tok.trim();
                                if !t.is_empty() {
                                    res.push(t.parse::<usize>().unwrap());
                                }
                            }
                            let (un, ud) = parse_frac(u_str);
                            let (vn, vd) = parse_frac(v_str);
                            if vn * 2 <= vd && !res.is_empty() {
                                let mut allowed = vec![false; p];
                                for &r in &res {
                                    allowed[r % p] = true;
                                }
                                rows.push(Row { un, ud, vn, vd, p, res, allowed });
                            }
                            i = re + 1;
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }
    rows.sort_by(|a, b| (a.un * b.ud).cmp(&(b.un * a.ud)));
    // Defensive admissibility invariants
    for (idx, r) in rows.iter().enumerate() {
        assert!(r.un > 0 && r.un * r.vd < r.vn * r.ud && r.vn * 2 <= r.vd, "invalid row bounds at {}", idx);
        for &res in &r.res {
            assert!(res < r.p, "residue {} >= p {} at row {}", res, r.p, idx);
        }
        if idx > 0 {
            let prev = &rows[idx - 1];
            assert!(prev.vn * r.ud <= r.un * prev.vd, "overlapping rows at {}", idx);
        }
    }
    rows
}

/// Build greedy CSF set A_N from T_N = U (uN, vN]∩(R mod p) U (N/2, N].
/// Returns (A_N, |T_N|, deletions).
fn build_greedy(rows: &[Row], n: usize, forbid_buf: &mut Vec<bool>, cand_buf: &mut Vec<usize>, kept_buf: &mut Vec<usize>, pref_buf: &mut Vec<usize>) -> (usize, usize, usize) {
    cand_buf.clear();
    let n128 = n as u128;
    for row in rows {
        let lo = ((row.un * n128) / row.ud) as usize + 1;
        let hi = ((row.vn * n128) / row.vd) as usize;
        if lo <= hi {
            let mut x = lo;
            while x <= hi {
                if row.allowed[x % row.p] {
                    cand_buf.push(x);
                }
                x += 1;
            }
        }
    }
    let half = n / 2 + 1;
    for x in half..=n {
        cand_buf.push(x);
    }
    let tn = cand_buf.len();

    if forbid_buf.len() < n + 1 {
        forbid_buf.resize(n + 1, false);
    }
    for x in &mut forbid_buf[..=n] {
        *x = false;
    }
    kept_buf.clear();
    pref_buf.clear();
    pref_buf.push(0);

    let mut del = 0usize;
    for &x in cand_buf.iter() {
        if forbid_buf[x] {
            del += 1;
            continue;
        }
        kept_buf.push(x);
        let new_len = kept_buf.len();
        let new_pref = pref_buf[new_len - 1] + x;
        pref_buf.push(new_pref);
        // Mark all sums of >= 2 consecutive ending at new_len - 1
        let mut s = x;
        let mut idx = new_len - 1;
        while idx > 0 {
            idx -= 1;
            s += kept_buf[idx];
            if s > n {
                break;
            }
            forbid_buf[s] = true;
        }
    }
    (kept_buf.len(), tn, del)
}

/// Independent O(|A| * k_max) full consecutive-sum scan (zero shared state with builder!).
fn verify_csf_independent(a: &[usize]) -> bool {
    if a.is_empty() {
        return true;
    }
    if a[0] < 1 {
        return false;
    }
    let n = *a.last().unwrap();
    for i in 1..a.len() {
        if a[i] <= a[i - 1] {
            return false;
        }
    }
    let mut mem = vec![false; n + 1];
    for &x in a {
        mem[x] = true;
    }
    for i in 0..a.len() {
        let mut s = a[i];
        for j in (i + 1)..a.len() {
            s += a[j];
            if s > n {
                break;
            }
            if mem[s] {
                return false;
            }
        }
    }
    true
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage:");
        eprintln!("  small_n_check <cert.json> sweep <rho_num> <rho_den> <n_lo> <n_hi> <stride> [verify_every=50]");
        eprintln!("  small_n_check <cert.json> cover <n_start> <n_target>");
        std::process::exit(2);
    }
    let path = &args[1];
    let mode = &args[2];
    let rows = load_rows(path);
    assert!(!rows.is_empty(), "no emitter rows");

    let mut forbid = Vec::new();
    let mut cand = Vec::new();
    let mut kept = Vec::new();
    let mut pref = Vec::new();
    let t0 = Instant::now();

    if mode == "sweep" {
        let rho_n: f64 = args[3].parse().unwrap();
        let rho_d: f64 = args[4].parse().unwrap();
        let rho = rho_n / rho_d;
        let n_lo: usize = args[5].parse().unwrap();
        let n_hi: usize = args[6].parse().unwrap();
        let stride: usize = args[7].parse().unwrap();
        let v_every: usize = if args.len() > 8 { args[8].parse().unwrap() } else { 50 };

        let mut max_off = f64::NEG_INFINITY;
        let mut max_off_n = 0usize;
        let mut max_del = 0usize;
        let mut max_del_n = 0usize;
        let mut n_checked = 0usize;
        let mut n_verified = 0usize;
        let mut last_below_11_20 = 0usize;

        let mut n = n_lo;
        while n <= n_hi {
            let (sz, tn, del) = build_greedy(&rows, n, &mut forbid, &mut cand, &mut kept, &mut pref);
            let off = rho * (n as f64) - (sz as f64);
            if off > max_off {
                max_off = off;
                max_off_n = n;
            }
            if del > max_del {
                max_del = del;
                max_del_n = n;
            }
            if 20 * sz <= 11 * n {
                last_below_11_20 = n;
            }
            if n_checked % v_every == 0 {
                assert!(verify_csf_independent(&kept), "CSF VIOLATION at N={}!", n);
                n_verified += 1;
            }
            let _ = tn;
            n_checked += 1;
            n += stride;
        }
        println!(
            "SWEEP_OK cert={} range=[{}..{}] stride={} checked={} verified={} max_offset={:.4} (at N={}) max_del={} (at N={}) last_le_11_20={} t={:.2}s",
            path, n_lo, n_hi, stride, n_checked, n_verified, max_off, max_off_n, max_del, max_del_n, last_below_11_20, t0.elapsed().as_secs_f64()
        );
    } else if mode == "cover" {
        let n_start: usize = args[3].parse().unwrap();
        let n_target: usize = args[4].parse().unwrap();
        // Rigorously certify 20*f(N) > 11*N for EVERY integer N in [n_start, n_target]
        // by chaining verified explicit sets A_M covering [M, floor((20*|A_M| - 1)/11)].
        let mut cur = n_start;
        let mut n_sets = 0usize;
        let mut max_del = 0usize;
        while cur <= n_target {
            let (sz, _tn, del) = build_greedy(&rows, cur, &mut forbid, &mut cand, &mut kept, &mut pref);
            assert!(verify_csf_independent(&kept), "CSF VIOLATION at M={}!", cur);
            if del > max_del {
                max_del = del;
            }
            if 20 * sz <= 11 * cur {
                // Step up by 1? Actually fail loudly so we know cur doesn't satisfy 20*f(cur) > 11*cur!
                println!("COVER_FAIL at M={} (|A|={}, 20*|A|={}, 11*M={})", cur, sz, 20 * sz, 11 * cur);
                std::process::exit(1);
            }
            let hi = (20 * sz - 1) / 11;
            assert!(hi >= cur);
            n_sets += 1;
            cur = hi + 1;
        }
        println!(
            "COVER_OK cert={} covered=[{}..{}] (reached {}) verified_sets={} max_del={} t={:.2}s",
            path, n_start, n_target, cur - 1, n_sets, max_del, t0.elapsed().as_secs_f64()
        );
    } else {
        eprintln!("unknown mode: {}", mode);
        std::process::exit(2);
    }
}
