use serde_json::Value;
use std::fs;
use std::time::Instant;

struct Row {
    un: usize,
    ud: usize,
    vn: usize,
    vd: usize,
    p: usize,
    mask: Vec<bool>,
}

fn parse_frac(s: &str) -> (usize, usize) {
    let t = s.trim();
    if let Some((a, b)) = t.split_once('/') {
        (a.trim().parse().unwrap(), b.trim().parse().unwrap())
    } else {
        (t.parse().unwrap(), 1)
    }
}

fn load_cert(path: &str) -> Vec<Row> {
    let txt = fs::read_to_string(path).expect("read cert");
    let v: Value = serde_json::from_str(&txt).expect("parse json");
    let arr = v["rows"].as_array().expect("rows array");
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let a = item.as_array().unwrap();
        let (un, ud) = parse_frac(a[0].as_str().unwrap());
        let (vn, vd) = parse_frac(a[1].as_str().unwrap());
        let p = a[2].as_u64().unwrap() as usize;
        let mut mask = vec![false; p];
        for r in a[3].as_array().unwrap() {
            mask[(r.as_u64().unwrap() as usize) % p] = true;
        }
        out.push(Row { un, ud, vn, vd, p, mask });
    }
    out
}

fn build_emit(rows: &[Row], n: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(n / 4);
    for r in rows {
        let lo = (r.un * n) / r.ud + 1;
        let hi = (r.vn * n) / r.vd;
        for x in lo..=hi {
            if x <= n / 2 && r.mask[x % r.p] {
                out.push(x);
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Exact greedy-from-below on `emits` followed by exact greedy-from-below on `(N/2, N]`.
/// Returns total `|A|`, leaving the exact CSF emitter subset in `a_buf` (and top-half in `top_out`).
fn eval_emits(emits: &[usize], n: usize, forb: &mut [u8], a_buf: &mut Vec<usize>, top_out: Option<&mut Vec<usize>>) -> usize {
    forb[..=n].fill(0);
    a_buf.clear();
    for &x in emits {
        if forb[x] != 0 {
            continue;
        }
        a_buf.push(x);
        let mut s = x;
        let mut k = a_buf.len() - 1;
        while k > 0 {
            k -= 1;
            s += a_buf[k];
            if s > n {
                break;
            }
            forb[s] = 1;
        }
    }
    let e_len = a_buf.len();
    let half = n / 2;
    if let Some(to) = top_out {
        to.clear();
    }
    // Now run greedy-from-below on `(half+1)..=n` (keeping `a_buf` containing ALL accepted elements
    // so sums combining top-emitter `x <= half` with `y > half` are properly forbidden!).
    let mut top = 0usize;
    let mut top_vec = Vec::with_capacity(half / 2);
    for y in (half + 1)..=n {
        if forb[y] != 0 {
            continue;
        }
        a_buf.push(y);
        top += 1;
        top_vec.push(y);
        // Mark suffix sums ending at `y` (only need those `<= n`; since `y > n/2`, at most 4 terms!)
        let mut s = y;
        let mut k = a_buf.len() - 1;
        while k > 0 {
            k -= 1;
            s += a_buf[k];
            if s > n {
                break;
            }
            forb[s] = 1;
        }
    }
    a_buf.truncate(e_len);
    let _ = top_vec;
    e_len + top
}

/// Rebuild exact full CSF vector `A` from emitter subset `emits` (for verification).
fn build_full_csf(emits: &[usize], n: usize, forb: &mut [u8]) -> Vec<usize> {
    forb[..=n].fill(0);
    let mut full = Vec::with_capacity(n * 3 / 5);
    let half = n / 2;
    for &x in emits {
        if x <= half && forb[x] == 0 {
            full.push(x);
            let mut s = x;
            let mut k = full.len() - 1;
            while k > 0 {
                k -= 1;
                s += full[k];
                if s > n {
                    break;
                }
                forb[s] = 1;
            }
        }
    }
    for y in (half + 1)..=n {
        if forb[y] == 0 {
            full.push(y);
            let mut s = y;
            let mut k = full.len() - 1;
            while k > 0 {
                k -= 1;
                s += full[k];
                if s > n {
                    break;
                }
                forb[s] = 1;
            }
        }
    }
    full
}

/// Full exact consecutive-sum-free verification of `a` inside `1..=n`.
fn verify_csf(a: &[usize], n: usize) -> bool {
    let mut in_a = vec![false; n + 1];
    for i in 0..a.len() {
        let x = a[i];
        if x == 0 || x > n || (i > 0 && x <= a[i - 1]) {
            return false;
        }
        in_a[x] = true;
    }
    for i in 0..a.len().saturating_sub(1) {
        let mut s = a[i];
        for j in (i + 1)..a.len() {
            s += a[j];
            if s > n {
                break;
            }
            if in_a[s] {
                return false;
            }
        }
    }
    true
}

/// Try exact 1- and 2-round single-element deletions among solo top-half hitters to boost `|A|`.
fn build_repaired(rows: &[Row], n: usize, forb: &mut [u8], a_buf: &mut Vec<usize>, verify: bool, deep: bool) -> usize {
    let base_emits = build_emit(rows, n);
    let mut best_sz = eval_emits(&base_emits, n, forb, a_buf, None);
    if 20 * best_sz > 11 * n && !verify {
        return best_sz;
    }
    let mut best_emits = a_buf.clone();
    let max_rounds = if deep { 6 } else { 1 };
    let cand_cap = if deep { 192 } else { 64 };
    let mut trial = Vec::with_capacity(best_emits.len());
    let mut tbuf = Vec::with_capacity(best_emits.len());
    let half = n / 2;
    let mut hit_cnt = vec![0u16; n + 1];
    for _round in 0..max_rounds {
        hit_cnt[..=n].fill(0);
        let m = best_emits.len();
        for l in 0..m.saturating_sub(1) {
            let mut s = best_emits[l];
            for r in (l + 1)..m {
                s += best_emits[r];
                if s > n {
                    break;
                }
                if s > half {
                    hit_cnt[s] = hit_cnt[s].saturating_add(1);
                }
            }
        }
        let mut solo_gain = vec![0u16; m];
        for l in 0..m.saturating_sub(1) {
            let mut s = best_emits[l];
            for r in (l + 1)..m {
                s += best_emits[r];
                if s > n {
                    break;
                }
                if s > half && hit_cnt[s] == 1 {
                    for t in l..=r {
                        solo_gain[t] = solo_gain[t].saturating_add(1);
                    }
                }
            }
        }
        let mut cands: Vec<(u16, usize)> = solo_gain
            .iter()
            .enumerate()
            .filter(|&(_, &g)| g >= 2)
            .map(|(i, &g)| (g, best_emits[i]))
            .collect();
        cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        cands.truncate(cand_cap);
        let mut improved = false;
        let mut round_best_sz = best_sz;
        let mut round_best_emits = Vec::new();
        for (_, drop_x) in &cands {
            trial.clear();
            for &e in &best_emits {
                if e != *drop_x {
                    trial.push(e);
                }
            }
            let sz2 = eval_emits(&trial, n, forb, &mut tbuf, None);
            if sz2 > round_best_sz {
                round_best_sz = sz2;
                round_best_emits = tbuf.clone();
                improved = true;
                if 20 * round_best_sz > 11 * n && !verify {
                    break;
                }
            }
        }
        // In deep mode, also try top-16 pairs if single deletion didn't cross 11/20
        if deep && 20 * round_best_sz <= 11 * n && !improved {
            let p_cap = cands.len().min(20);
            'outer: for i in 0..p_cap {
                let d1 = cands[i].1;
                for j in (i + 1)..p_cap {
                    let d2 = cands[j].1;
                    trial.clear();
                    for &e in &best_emits {
                        if e != d1 && e != d2 {
                            trial.push(e);
                        }
                    }
                    let sz2 = eval_emits(&trial, n, forb, &mut tbuf, None);
                    if sz2 > round_best_sz {
                        round_best_sz = sz2;
                        round_best_emits = tbuf.clone();
                        improved = true;
                        if 20 * round_best_sz > 11 * n && !verify {
                            break 'outer;
                        }
                    }
                }
            }
        }
        if improved {
            best_sz = round_best_sz;
            best_emits = round_best_emits;
            if 20 * best_sz > 11 * n && !verify {
                break;
            }
        } else {
            break;
        }
    }
    if verify {
        let full = build_full_csf(&best_emits, n, forb);
        assert_eq!(full.len(), best_sz);
        assert!(verify_csf(&full, n), "CSF verification FAILED at N={}", n);
    }
    best_sz
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: low_n_repair <cert.json> <lo> <hi> [verify_every] [deep]");
        std::process::exit(1);
    }
    let cert_path = &args[1];
    let lo: usize = args[2].parse().unwrap();
    let hi: usize = args[3].parse().unwrap();
    let v_every: usize = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(50);
    let deep: bool = args.get(5).map(|s| s == "deep" || s == "1").unwrap_or(false);

    let rows = load_cert(cert_path);
    let t0 = Instant::now();
    let mut forb = vec![0u8; hi + 2];
    let mut a_buf = Vec::with_capacity(hi / 3);
    let mut cur = lo;
    let mut sets = 0usize;
    let mut fails = 0usize;
    let mut first_fail = 0usize;
    while cur <= hi {
        let do_v = (sets % v_every == 0) || cur == lo || cur >= hi - 50;
        let sz = build_repaired(&rows, cur, &mut forb, &mut a_buf, do_v, deep);
        sets += 1;
        if 20 * sz <= 11 * cur {
            if fails == 0 {
                first_fail = cur;
            }
            fails += 1;
            if fails <= 20 {
                println!("FAIL M={} |A|={} diff={}", cur, sz, (20 * sz as i64) - (11 * cur as i64));
            }
            cur += 1;
        } else {
            let reach = (20 * sz - 1) / 11;
            cur = reach + 1;
        }
    }
    println!(
        "DONE cert={} deep={} range=[{}..{}] sets={} fails={} first_fail={} t={:.2}s",
        cert_path,
        deep,
        lo,
        hi,
        sets,
        fails,
        first_fail,
        t0.elapsed().as_secs_f64()
    );
}
