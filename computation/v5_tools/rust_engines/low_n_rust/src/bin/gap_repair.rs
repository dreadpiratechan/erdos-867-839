use serde_json::Value;
use std::fs;

struct Row { un: usize, ud: usize, vn: usize, vd: usize, p: usize, mask: Vec<bool> }
fn parse_frac(s: &str) -> (usize, usize) {
    let t = s.trim();
    if let Some((a, b)) = t.split_once('/') { (a.trim().parse().unwrap(), b.trim().parse().unwrap()) }
    else { (t.parse().unwrap(), 1) }
}
fn load_cert(path: &str) -> Vec<Row> {
    let v: Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    v["rows"].as_array().unwrap().iter().map(|item| {
        let a = item.as_array().unwrap();
        let (un, ud) = parse_frac(a[0].as_str().unwrap());
        let (vn, vd) = parse_frac(a[1].as_str().unwrap());
        let p = a[2].as_u64().unwrap() as usize;
        let mut mask = vec![false; p];
        for r in a[3].as_array().unwrap() { mask[(r.as_u64().unwrap() as usize) % p] = true; }
        Row { un, ud, vn, vd, p, mask }
    }).collect()
}
fn eval_full(emits: &[usize], n: usize, forb: &mut [u8], low_out: &mut Vec<usize>, full_out: Option<&mut Vec<usize>>) -> usize {
    forb[..=n].fill(0);
    low_out.clear();
    let half = n / 2;
    for &x in emits {
        if x > half || forb[x] != 0 { continue; }
        low_out.push(x);
        let mut s = x;
        let mut k = low_out.len() - 1;
        while k > 0 { k -= 1; s += low_out[k]; if s > n { break; } forb[s] = 1; }
    }
    let e_len = low_out.len();
    let mut top = 0usize;
    let mut all = if full_out.is_some() { low_out.clone() } else { Vec::new() };
    let mut tail = low_out.clone();
    for y in (half + 1)..=n {
        if forb[y] != 0 { continue; }
        tail.push(y);
        if full_out.is_some() { all.push(y); }
        top += 1;
        let mut s = y;
        let mut k = tail.len() - 1;
        while k > 0 { k -= 1; s += tail[k]; if s > n { break; } forb[s] = 1; }
    }
    if let Some(fo) = full_out { *fo = all; }
    e_len + top
}
fn verify_csf(a: &[usize], n: usize) -> bool {
    let mut mem = vec![false; n + 1];
    for i in 0..a.len() {
        if a[i] == 0 || a[i] > n || mem[a[i]] { return false; }
        if i > 0 && a[i] <= a[i - 1] { return false; }
        mem[a[i]] = true;
    }
    for i in 0..a.len() {
        let mut s = a[i];
        for j in (i + 1)..a.len() {
            s += a[j];
            if s > n { break; }
            if mem[s] { return false; }
        }
    }
    true
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cert = &args[1];
    let out_json = &args[2];
    let rows = load_cert(cert);
    let targets: Vec<usize> = args[3..].iter().map(|s| s.parse().unwrap()).collect();
    let mut results = Vec::new();
    for n in targets {
        let half = n / 2;
        let need = (11 * n) / 20 + 1;
        let mut emits = Vec::new();
        for r in &rows {
            let lo = (r.un * n) / r.ud + 1;
            let hi = (r.vn * n) / r.vd;
            for x in lo..=hi { if x <= half && r.mask[x % r.p] { emits.push(x); } }
        }
        emits.sort_unstable();
        emits.dedup();
        let mut forb = vec![0u8; n + 2];
        let mut low = Vec::new();
        let mut tmp = Vec::new();
        let mut best_sz = eval_full(&emits, n, &mut forb, &mut low, None);
        let mut best_low = low.clone();
        // Repeated delete solo-hit + insert free lower-half elements!
        for _pass in 0..20 {
            if best_sz >= need { break; }
            let m = best_low.len();
            let mut hit_cnt = vec![0u16; n + 2];
            for l in 0..m {
                let mut s = best_low[l];
                for r in (l + 1)..m {
                    s += best_low[r];
                    if s > n { break; }
                    if s > half { hit_cnt[s] = hit_cnt[s].saturating_add(1); }
                }
            }
            let mut solo = vec![0u16; m];
            for l in 0..m {
                let mut s = best_low[l];
                for r in (l + 1)..m {
                    s += best_low[r];
                    if s > n { break; }
                    if s > half && hit_cnt[s] == 1 {
                        for t in l..=r { solo[t] = solo[t].saturating_add(1); }
                    }
                }
            }
            let mut cands: Vec<(u16, usize)> = solo.iter().enumerate().filter(|&(_, &g)| g >= 2).map(|(i, &g)| (g, best_low[i])).collect();
            cands.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            cands.truncate(120);
            let mut improved = false;
            let mut trial = Vec::with_capacity(m + 2);
            for &(_, dx) in &cands {
                trial.clear();
                for &e in &best_low { if e != dx { trial.push(e); } }
                let sz2 = eval_full(&trial, n, &mut forb, &mut tmp, None);
                if sz2 > best_sz {
                    best_sz = sz2;
                    best_low = tmp.clone();
                    improved = true;
                    break;
                }
            }
            if improved { continue; }
            // Try adding any single free element in [n/8..=half] (only those NOT currently forbidden!)
            let mut in_low = vec![false; half + 1];
            for &e in &best_low { in_low[e] = true; }
            let mut forb_low = vec![false; half + 1];
            for l in 0..m {
                let mut s = best_low[l];
                for r in (l + 1)..m {
                    s += best_low[r];
                    if s > half { break; }
                    forb_low[s] = true;
                }
            }
            for x in (n / 8)..=half {
                if in_low[x] || forb_low[x] { continue; }
                trial.clear();
                let mut inserted = false;
                for &e in &best_low {
                    if !inserted && x < e { trial.push(x); inserted = true; }
                    trial.push(e);
                }
                if !inserted { trial.push(x); }
                let sz2 = eval_full(&trial, n, &mut forb, &mut tmp, None);
                if sz2 > best_sz {
                    best_sz = sz2;
                    best_low = tmp.clone();
                    improved = true;
                    break;
                }
            }
            if !improved { break; }
        }
        let mut full = Vec::new();
        let sz_check = eval_full(&best_low, n, &mut forb, &mut tmp, Some(&mut full));
        let ok = verify_csf(&full, n) && sz_check == full.len();
        println!("N={} need={} got={} diff={} csf={}", n, need, full.len(), (20 * full.len() as i64) - (11 * n as i64), ok);
        assert!(ok);
        results.push(serde_json::json!({
            "N": n, "card": full.len(), "need": need,
            "diff": (20 * full.len() as i64) - (11 * n as i64),
            "csf_verified": ok, "A": full
        }));
    }
    fs::write(out_json, serde_json::to_string(&results).unwrap()).unwrap();
}
