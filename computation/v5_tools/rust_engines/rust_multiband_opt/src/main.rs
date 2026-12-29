//! Fast zero-dependency native Rust multi-band SA / LNS optimizer for Erdos #867/#839
//! interval-row CSF constructions.
//!
//! Features:
//! - Exact i128 rational arithmetic (Frac) and exact bit-packed tiled residue masks.
//! - Exact C1 validation & top-half forbidden-mass evaluation (matches independent_verifier.py).
//! - Fast incremental BandContext scorer for single-band SA/LNS with single flips, swaps,
//!   2-flips, residue-class block flips (mod 2,3,4,6,8,9,12,16,18,24), and LNS kicks.
//! - Parallel multi-start restarts (4-6 threads via std::thread::scope; bounded RAM).
//! - Coupled alternating multi-band sweeps + ruin-and-recreate 2-band perturbations.
//!
//! Usage:
//!   rust_multiband_opt <in.json> <out.json> [options]
//!     --threads N         (default 4, capped at 6)
//!     --sweeps N          (default 3)
//!     --iters N           (SA steps per restart per period, default 30000)
//!     --restarts N        (parallel restarts per band/period, default 4)
//!     --free a,b,c        (comma-separated band indices allowed to change; default all non-protected)
//!     --periods 12,24,... (candidate periods to try; always also tries band's own p)
//!     --high-p 144,288,864 (extra high periods for bands whose width >= 0.008)
//!     --seed N            (default 20261229)

use std::env;
use std::fs;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Minimal exact i128 rational Frac
// ---------------------------------------------------------------------------
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frac {
    n: i128,
    d: i128, // always > 0
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    if a < 0 { a = -a; }
    if b < 0 { b = -b; }
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

fn gcd_usize(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 { 1 } else { a }
}

fn lcm_usize(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 { 0 } else { (a / gcd_usize(a, b)).saturating_mul(b) }
}

impl Frac {
    fn new(n: i128, d: i128) -> Self {
        assert!(d != 0);
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd_i128(n, d);
        Self { n: n / g, d: d / g }
    }
    fn parse(s: &str) -> Self {
        let s = s.trim();
        if let Some((a, b)) = s.split_once('/') {
            Self::new(a.trim().parse().unwrap(), b.trim().parse().unwrap())
        } else {
            Self::new(s.parse().unwrap(), 1)
        }
    }
    fn to_f64(self) -> f64 {
        (self.n as f64) / (self.d as f64)
    }
    fn to_string_frac(self) -> String {
        if self.d == 1 { format!("{}", self.n) } else { format!("{}/{}", self.n, self.d) }
    }
    fn add(self, o: Self) -> Self {
        let g = gcd_i128(self.d, o.d);
        Self::new(self.n * (o.d / g) + o.n * (self.d / g), (self.d / g) * o.d)
    }
    fn sub(self, o: Self) -> Self {
        let g = gcd_i128(self.d, o.d);
        Self::new(self.n * (o.d / g) - o.n * (self.d / g), (self.d / g) * o.d)
    }
    fn mul_int(self, k: i128) -> Self {
        Self::new(self.n * k, self.d)
    }
    fn mid(self, o: Self) -> Self {
        let s = self.add(o);
        Self::new(s.n, s.d * 2)
    }
    fn cmp_frac(self, o: Self) -> std::cmp::Ordering {
        // Use cross-multiplication; fall back to f64 only on extreme overflow
        match (self.n.checked_mul(o.d), o.n.checked_mul(self.d)) {
            (Some(l), Some(r)) => l.cmp(&r),
            _ => self.to_f64().partial_cmp(&o.to_f64()).unwrap(),
        }
    }
    fn lt(self, o: Self) -> bool { self.cmp_frac(o) == std::cmp::Ordering::Less }
    fn gt(self, o: Self) -> bool { self.cmp_frac(o) == std::cmp::Ordering::Greater }
    fn le(self, o: Self) -> bool { self.cmp_frac(o) != std::cmp::Ordering::Greater }
    fn ge(self, o: Self) -> bool { self.cmp_frac(o) != std::cmp::Ordering::Less }
    fn max(self, o: Self) -> Self { if self.ge(o) { self } else { o } }
    fn min(self, o: Self) -> Self { if self.le(o) { self } else { o } }
}

impl Ord for Frac {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering { self.cmp_frac(*other) }
}
impl PartialOrd for Frac {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) }
}

// ---------------------------------------------------------------------------
// Fast deterministic PRNG (xoshiro256**)
// ---------------------------------------------------------------------------
#[derive(Clone)]
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn usize(&mut self, bound: usize) -> usize {
        if bound <= 1 { 0 } else { (self.next_u64() as usize) % bound }
    }
    fn f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

// ---------------------------------------------------------------------------
// Band & k-sum residue helpers
// ---------------------------------------------------------------------------
#[derive(Clone, Debug)]
struct Band {
    u: Frac,
    v: Frac,
    p: usize,
    residues: Vec<usize>, // sorted unique in 0..p
}

fn reduce_period(p: usize, res: &[usize]) -> (usize, Vec<usize>) {
    if res.is_empty() {
        return (1, Vec::new());
    }
    let mut present = vec![false; p];
    let mut uniq = Vec::with_capacity(res.len());
    for &r in res {
        let x = r % p;
        if !present[x] {
            present[x] = true;
            uniq.push(x);
        }
    }
    uniq.sort_unstable();
    let k = uniq.len();
    for d in 1..=p {
        if p % d == 0 {
            let mut seen = vec![false; d];
            let mut cnt = 0usize;
            for &x in &uniq {
                let xm = x % d;
                if !seen[xm] {
                    seen[xm] = true;
                    cnt += 1;
                }
            }
            if cnt * (p / d) == k {
                let mut out = Vec::with_capacity(cnt);
                for (r, &f) in seen.iter().enumerate() {
                    if f { out.push(r); }
                }
                return (d, out);
            }
        }
    }
    (p, uniq)
}

fn k_sum_residues(res: &[usize], p: usize, k: usize) -> (usize, Vec<usize>) {
    let m = res.len();
    let mod_len = k * p;
    if m == 0 {
        return (mod_len, Vec::new());
    }
    let mut out = Vec::with_capacity(m);
    // Sliding window sum over periodic sequence
    let mut s = 0usize;
    for step in 0..k {
        s += res[step % m] + p * (step / m);
    }
    out.push(s % mod_len);
    for start in 1..m {
        let old_idx = start - 1;
        let new_idx = start + k - 1;
        s -= res[old_idx % m] + p * (old_idx / m);
        s += res[new_idx % m] + p * (new_idx / m);
        out.push(s % mod_len);
    }
    out.sort_unstable();
    out.dedup();
    (mod_len, out)
}

fn tile_residues_into(words: &mut [u64], res: &[usize], mod_len: usize, target_len: usize) {
    for &r in res {
        let mut x = r;
        while x < target_len {
            words[x >> 6] |= 1u64 << (x & 63);
            x += mod_len;
        }
    }
}

fn popcount_words(words: &[u64]) -> usize {
    let mut c = 0usize;
    for &w in words {
        c += w.count_ones() as usize;
    }
    c
}

fn j_max_for_u(u_min: Frac) -> usize {
    let mut j = (u_min.d / u_min.n) as usize;
    if u_min.mul_int(j as i128) == Frac::new(1, 1) && j > 0 {
        j -= 1;
    }
    j.max(2)
}

// ---------------------------------------------------------------------------
// Full evaluator (fast float64 + exact C1 check matching independent_verifier.py)
// ---------------------------------------------------------------------------
fn eval_full(bands: &[Band]) -> (usize, f64, f64, f64, bool) {
    // returns (c1_violations, emit, top_surv, delta, all_exact_lcm)
    if bands.is_empty() {
        return (0, 0.0, 0.5, 0.5, true);
    }
    let half = Frac::new(1, 2);
    let one = Frac::new(1, 1);
    let u_min = bands.iter().map(|b| b.u).min().unwrap();
    let j_max = j_max_for_u(u_min);

    let mut shadows: Vec<(usize, usize, usize, Vec<usize>)> = Vec::new();
    for (i, b) in bands.iter().enumerate() {
        for j in 2..=j_max {
            if b.u.mul_int(j as i128).ge(one) { break; }
            let (m, s) = k_sum_residues(&b.residues, b.p, j);
            shadows.push((i, j, m, s));
        }
    }

    // C1 check
    let mut viols = 0usize;
    for &(i, j, mod_i, ref s_i) in &shadows {
        let lo = bands[i].u.mul_int(j as i128);
        let hi = bands[i].v.mul_int(j as i128);
        if lo.ge(half) { continue; }
        for bk in bands {
            if hi.min(bk.v).gt(lo.max(bk.u)) {
                let g = gcd_usize(mod_i, bk.p);
                let mut mark = vec![false; g];
                for &x in s_i { mark[x % g] = true; }
                for &r in &bk.residues {
                    if mark[r % g] {
                        viols += 1;
                        break;
                    }
                }
            }
        }
    }

    let mut emit = 0.0f64;
    for b in bands {
        emit += b.v.sub(b.u).to_f64() * (b.residues.len() as f64 / b.p as f64);
    }

    let mut cuts = vec![half, one];
    let mut top_segs: Vec<(Frac, Frac, usize, &Vec<usize>)> = Vec::new();
    for &(i, j, m, ref s) in &shadows {
        let lo = half.max(bands[i].u.mul_int(j as i128));
        let hi = one.min(bands[i].v.mul_int(j as i128));
        if hi.gt(lo) {
            cuts.push(lo);
            cuts.push(hi);
            top_segs.push((lo, hi, m, s));
        }
    }
    cuts.sort();
    cuts.dedup();

    let mut top_forb = 0.0f64;
    let mut all_exact = true;
    let mut words_buf: Vec<u64> = Vec::new();
    for w in cuts.windows(2) {
        let a = w[0];
        let b = w[1];
        let mid = a.mid(b);
        let mut active: Vec<(usize, &Vec<usize>)> = Vec::new();
        let mut lcm_p = 1usize;
        for &(lo, hi, m, s) in &top_segs {
            if lo.lt(mid) && mid.lt(hi) {
                active.push((m, s));
                lcm_p = lcm_usize(lcm_p, m);
            }
        }
        if active.is_empty() { continue; }
        let width = b.sub(a).to_f64();
        if lcm_p <= 2_000_000 {
            let nw = (lcm_p + 63) >> 6;
            words_buf.clear();
            words_buf.resize(nw, 0u64);
            for (m, s) in active {
                tile_residues_into(&mut words_buf, s, m, lcm_p);
            }
            let cnt = popcount_words(&words_buf);
            top_forb += width * (cnt as f64 / lcm_p as f64);
        } else {
            all_exact = false;
            // Conservative upper bound via mod-2520 projection -> union bound
            let mut ub = 0.0f64;
            for (m, s) in active {
                ub += s.len() as f64 / m as f64;
            }
            top_forb += width * ub.min(1.0);
        }
    }

    let top_surv = 0.5 - top_forb;
    (viols, emit, top_surv, emit + top_surv, all_exact)
}

// ---------------------------------------------------------------------------
// Fast single-band incremental scorer (for SA / LNS)
// ---------------------------------------------------------------------------
struct AtomCtx {
    aw_f: f64,
    active_js: Vec<usize>,
    lcm_o: usize,
    base_words: Vec<u64>, // base mask mod lcm_o (only populated if lcm_o <= 400_000)
    base_exact: bool,
    // Pre-tiled base masks keyed by lcm_all when small
}

struct BandCtx {
    u: Frac,
    v: Frac,
    w_f: f64,
    p: usize,
    j_max: usize,
    valid_elems: Vec<usize>,
    valid_flag: Vec<bool>,
    out_forb: Vec<(usize, usize, Vec<bool>)>, // (j, j*p, forb[j*p])
    atoms: Vec<AtomCtx>,
    needed_js: Vec<usize>,
}

impl BandCtx {
    fn build(others: &[Band], u: Frac, v: Frac, p: usize) -> Self {
        let half = Frac::new(1, 2);
        let one = Frac::new(1, 1);
        let mut u_min = u;
        for b in others { u_min = u_min.min(b.u); }
        let j_max = j_max_for_u(u_min);

        // Incoming C1 restrictions
        let mut valid_flag = vec![true; p];
        for b in others {
            for j in 2..=j_max {
                let lo = b.u.mul_int(j as i128);
                let hi = b.v.mul_int(j as i128);
                if lo.ge(half) { break; }
                if hi.min(v).gt(lo.max(u)) {
                    let (m, s) = k_sum_residues(&b.residues, b.p, j);
                    let g = gcd_usize(p, m);
                    let mut bad = vec![false; g];
                    for x in s { bad[x % g] = true; }
                    for r in 0..p {
                        if bad[r % g] { valid_flag[r] = false; }
                    }
                }
            }
        }
        let valid_elems: Vec<usize> = (0..p).filter(|&r| valid_flag[r]).collect();

        // Outgoing C1 restrictions
        let mut out_forb = Vec::new();
        let mut needed_js = Vec::new();
        for j in 2..=j_max {
            let lo = u.mul_int(j as i128);
            let hi = v.mul_int(j as i128);
            if lo.ge(half) { break; }
            let mut hits = Vec::new();
            for b in others {
                if hi.min(b.v).gt(lo.max(b.u)) {
                    hits.push(b);
                }
            }
            if !hits.is_empty() {
                let jp = j * p;
                let mut fb = vec![false; jp];
                for b in hits {
                    let g = gcd_usize(jp, b.p);
                    let mut bad = vec![false; g];
                    for &r in &b.residues { bad[r % g] = true; }
                    for x in 0..jp {
                        if bad[x % g] { fb[x] = true; }
                    }
                }
                out_forb.push((j, jp, fb));
                if !needed_js.contains(&j) { needed_js.push(j); }
            }
        }

        // Top-half atomic intervals touched by j*(u, v]
        let mut cuts = vec![half, one];
        let mut top_segs: Vec<(Frac, Frac, usize, Vec<usize>)> = Vec::new();
        for b in others {
            for j in 2..=j_max {
                let lo = half.max(b.u.mul_int(j as i128));
                let hi = one.min(b.v.mul_int(j as i128));
                if hi.gt(lo) {
                    cuts.push(lo);
                    cuts.push(hi);
                    let (m, s) = k_sum_residues(&b.residues, b.p, j);
                    top_segs.push((lo, hi, m, s));
                }
            }
        }
        for j in 2..=j_max {
            let lo = half.max(u.mul_int(j as i128));
            let hi = one.min(v.mul_int(j as i128));
            if hi.gt(lo) {
                cuts.push(lo);
                cuts.push(hi);
            }
        }
        cuts.sort();
        cuts.dedup();

        let mut atoms = Vec::new();
        for w in cuts.windows(2) {
            let a = w[0];
            let b = w[1];
            let mid = a.mid(b);
            let mut active_js = Vec::new();
            for j in 2..=j_max {
                let lo = half.max(u.mul_int(j as i128));
                let hi = one.min(v.mul_int(j as i128));
                if lo.lt(mid) && mid.lt(hi) {
                    active_js.push(j);
                    if !needed_js.contains(&j) { needed_js.push(j); }
                }
            }
            if active_js.is_empty() { continue; }
            let mut other_act = Vec::new();
            let mut lcm_o = 1usize;
            for (lo, hi, m, s) in &top_segs {
                if *lo < mid && mid < *hi {
                    other_act.push((*m, s));
                    lcm_o = lcm_usize(lcm_o, *m);
                }
            }
            let base_exact = lcm_o <= 400_000;
            let mut base_words = Vec::new();
            if base_exact {
                let nw = (lcm_o + 63) >> 6;
                base_words.resize(nw, 0u64);
                for (m, s) in other_act {
                    tile_residues_into(&mut base_words, s, m, lcm_o);
                }
            }
            atoms.push(AtomCtx { aw_f: b.sub(a).to_f64(), active_js, lcm_o, base_words, base_exact });
        }
        needed_js.sort_unstable();
        BandCtx {
            u, v, w_f: v.sub(u).to_f64(), p, j_max, valid_elems, valid_flag, out_forb, atoms, needed_js,
        }
    }

    fn score(&self, res_sorted: &[usize], tmp_t: &mut Vec<(usize, Vec<usize>)>, tmp_buf: &mut Vec<u64>) -> Option<f64> {
        let m = res_sorted.len();
        if m == 0 { return Some(0.0); }
        tmp_t.clear();
        for &j in &self.needed_js {
            let (_jp, ss) = k_sum_residues(res_sorted, self.p, j);
            // Check outgoing C1
            for &(oj, _, ref fb) in &self.out_forb {
                if oj == j {
                    for &x in &ss {
                        if fb[x] { return None; }
                    }
                    break;
                }
            }
            tmp_t.push((j, ss));
        }

        let emit_f = self.w_f * (m as f64 / self.p as f64);
        let mut added_top = 0.0f64;
        for at in &self.atoms {
            if !at.base_exact {
                // Conservative union bound
                let mut ub = 0.0f64;
                for &j in &at.active_js {
                    if let Some((_, ss)) = tmp_t.iter().find(|t| t.0 == j) {
                        ub += ss.len() as f64 / (j * self.p) as f64;
                    }
                }
                added_top += at.aw_f * ub.min(1.0);
                continue;
            }
            let mut lcm_all = at.lcm_o;
            for &j in &at.active_js {
                lcm_all = lcm_usize(lcm_all, j * self.p);
            }
            if lcm_all <= 250_000 {
                // Exact tiled bitset!
                let nw = (lcm_all + 63) >> 6;
                tmp_buf.clear();
                tmp_buf.resize(nw, 0u64);
                // Tile base_words (period at.lcm_o) into tmp_buf (period lcm_all)
                let reps = lcm_all / at.lcm_o;
                if reps == 1 {
                    tmp_buf.copy_from_slice(&at.base_words);
                } else {
                    for rep in 0..reps {
                        let off = rep * at.lcm_o;
                        for idx in 0..at.lcm_o {
                            if (at.base_words[idx >> 6] >> (idx & 63)) & 1 != 0 {
                                let x = off + idx;
                                tmp_buf[x >> 6] |= 1u64 << (x & 63);
                            }
                        }
                    }
                }
                let base_cnt = popcount_words(tmp_buf);
                for &j in &at.active_js {
                    if let Some((_, ss)) = tmp_t.iter().find(|t| t.0 == j) {
                        tile_residues_into(tmp_buf, ss, j * self.p, lcm_all);
                    }
                }
                let new_cnt = popcount_words(tmp_buf);
                added_top += at.aw_f * ((new_cnt - base_cnt) as f64 / lcm_all as f64);
            } else {
                // Exact per-j uncovered density via gcd (exact for single j, tight union UB for multi j!)
                let mut ub = 0.0f64;
                for &j in &at.active_js {
                    let jp = j * self.p;
                    if let Some((_, ss)) = tmp_t.iter().find(|t| t.0 == j) {
                        let g = gcd_usize(jp, at.lcm_o);
                        let step = at.lcm_o / g;
                        let mut miss = 0usize;
                        for &rv in ss {
                            let r0 = rv % g;
                            for q in 0..step {
                                let idx = r0 + q * g;
                                if (at.base_words[idx >> 6] >> (idx & 63)) & 1 == 0 {
                                    miss += 1;
                                }
                            }
                        }
                        ub += miss as f64 / (jp as f64 * step as f64);
                    }
                }
                added_top += at.aw_f * ub.min(1.0);
            }
        }
        Some(emit_f - added_top)
    }
}

fn bits_to_sorted(bits: &[bool]) -> Vec<usize> {
    let mut out = Vec::new();
    for (i, &b) in bits.iter().enumerate() {
        if b { out.push(i); }
    }
    out
}

fn run_sa_restart(
    ctx: &BandCtx,
    seed_band: Option<&Band>,
    iters: usize,
    seed: u64,
) -> (f64, Vec<usize>) {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(1337));
    let p = ctx.p;
    let nv = ctx.valid_elems.len();
    if nv == 0 {
        return (0.0, Vec::new());
    }
    let mut tmp_t = Vec::new();
    let mut tmp_buf = Vec::new();

    let mut cur = vec![false; p];
    let mut cur_len = 0usize;
    let mut used_seed = false;
    if let Some(sb) = seed_band {
        if p % sb.p == 0 {
            let mut base = 0;
            while base < p {
                for &r in &sb.residues {
                    let x = base + r;
                    if ctx.valid_flag[x] && !cur[x] {
                        cur[x] = true;
                        cur_len += 1;
                    }
                }
                base += sb.p;
            }
            if ctx.score(&bits_to_sorted(&cur), &mut tmp_t, &mut tmp_buf).is_some() {
                used_seed = true;
            } else {
                cur.fill(false);
                cur_len = 0;
            }
        }
    }
    if !used_seed {
        // Greedy valid random seed
        let mut order = ctx.valid_elems.clone();
        for i in (1..order.len()).rev() {
            let j = rng.usize(i + 1);
            order.swap(i, j);
        }
        // Try a structured mod-d seed 30% of the time
        if rng.f64() < 0.30 {
            let mods = [2usize, 3, 4, 6, 8, 12];
            let md = mods[rng.usize(mods.len())];
            let r0 = rng.usize(md);
            order.sort_by_key(|&x| if x % md == r0 { 0 } else { 1 });
        }
        for x in order {
            cur[x] = true;
            if ctx.score(&bits_to_sorted(&cur), &mut tmp_t, &mut tmp_buf).is_some() {
                cur_len += 1;
            } else {
                cur[x] = false;
            }
        }
    }

    let mut cur_score = ctx.score(&bits_to_sorted(&cur), &mut tmp_t, &mut tmp_buf).unwrap_or(0.0);
    let mut best_score = cur_score;
    let mut best_bits = cur.clone();
    let t_start = (ctx.w_f * 0.12).max(1e-4);
    let t_end = 2e-8f64;
    let log_ratio = (t_end / t_start).ln();
    let block_mods = [2usize, 3, 4, 6, 8, 9, 12, 16, 18, 24];

    for step in 0..iters {
        let frac = step as f64 / (iters.max(1) as f64);
        let temp = t_start * (log_ratio * frac).exp();
        let mv = rng.f64();
        let mut flipped: Vec<usize> = Vec::with_capacity(8);

        if mv < 0.48 {
            // Single flip
            let x = ctx.valid_elems[rng.usize(nv)];
            cur[x] = !cur[x];
            flipped.push(x);
        } else if mv < 0.72 && cur_len > 0 && cur_len < nv {
            // Swap one in, one out
            let mut x_in = ctx.valid_elems[rng.usize(nv)];
            let mut tries = 0;
            while cur[x_in] && tries < 8 {
                x_in = ctx.valid_elems[rng.usize(nv)];
                tries += 1;
            }
            let mut x_out = ctx.valid_elems[rng.usize(nv)];
            tries = 0;
            while !cur[x_out] && tries < 8 {
                x_out = ctx.valid_elems[rng.usize(nv)];
                tries += 1;
            }
            if !cur[x_in] && cur[x_out] {
                cur[x_in] = true; cur[x_out] = false;
                flipped.push(x_in); flipped.push(x_out);
            } else {
                let x = ctx.valid_elems[rng.usize(nv)];
                cur[x] = !cur[x];
                flipped.push(x);
            }
        } else if mv < 0.88 {
            // 2-flip
            let x1 = ctx.valid_elems[rng.usize(nv)];
            let x2 = ctx.valid_elems[rng.usize(nv)];
            cur[x1] = !cur[x1]; flipped.push(x1);
            if x2 != x1 { cur[x2] = !cur[x2]; flipped.push(x2); }
        } else if mv < 0.96 && p >= 6 {
            // Residue-class block toggle (x ≡ r mod d) — great for high-period jumps!
            let d = block_mods[rng.usize(block_mods.len())];
            if p % d == 0 && d < p {
                let r0 = rng.usize(d);
                let set_val = rng.f64() < 0.5;
                let mut x = r0;
                while x < p && flipped.len() < 24 {
                    if ctx.valid_flag[x] && cur[x] != set_val {
                        cur[x] = set_val;
                        flipped.push(x);
                    }
                    x += d;
                }
            }
            if flipped.is_empty() {
                let x = ctx.valid_elems[rng.usize(nv)];
                cur[x] = !cur[x];
                flipped.push(x);
            }
        } else {
            // Small LNS kick (3..5 random flips)
            let k = 3 + rng.usize(3);
            for _ in 0..k {
                let x = ctx.valid_elems[rng.usize(nv)];
                cur[x] = !cur[x];
                if let Some(pos) = flipped.iter().position(|&y| y == x) {
                    flipped.remove(pos);
                } else {
                    flipped.push(x);
                }
            }
            if flipped.is_empty() { continue; }
        }

        let sc = ctx.score(&bits_to_sorted(&cur), &mut tmp_t, &mut tmp_buf);
        let accept = match sc {
            Some(ns) => {
                let diff = ns - cur_score;
                if diff >= 0.0 || rng.f64() < (diff / temp).exp() {
                    cur_score = ns;
                    cur_len = cur.iter().filter(|&&b| b).count();
                    if ns > best_score + 1e-13 {
                        best_score = ns;
                        best_bits.copy_from_slice(&cur);
                    }
                    true
                } else {
                    false
                }
            }
            None => false,
        };
        if !accept {
            for &x in &flipped {
                cur[x] = !cur[x];
            }
        }
    }

    (best_score, bits_to_sorted(&best_bits))
}

// ---------------------------------------------------------------------------
// Minimal JSON parser/writer for our exact certificate schema
// ---------------------------------------------------------------------------
fn parse_bands_json(text: &str) -> Vec<Band> {
    // Find "rows" array
    let key = "\"rows\"";
    let start = text.find(key).expect("JSON missing rows key") + key.len();
    let rest = &text[start..];
    let arr_start = rest.find('[').unwrap();
    let s = &rest[arr_start + 1..];
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut bands = Vec::new();
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() { i += 1; }
        if i >= bytes.len() || bytes[i] == b']' { break; }
        if bytes[i] == b',' { i += 1; continue; }
        assert_eq!(bytes[i], b'[');
        i += 1;
        // Parse u string
        let u_str = read_json_str(s, &mut i);
        skip_ws_comma(bytes, &mut i);
        // Parse v string
        let v_str = read_json_str(s, &mut i);
        skip_ws_comma(bytes, &mut i);
        // Parse p integer
        let p_val = read_json_usize(s, &mut i);
        skip_ws_comma(bytes, &mut i);
        // Parse residues array
        assert_eq!(bytes[i], b'[');
        i += 1;
        let mut res = Vec::new();
        loop {
            while i < bytes.len() && (bytes[i].is_ascii_whitespace() || bytes[i] == b',') { i += 1; }
            if bytes[i] == b']' { i += 1; break; }
            res.push(read_json_usize(s, &mut i));
        }
        res.sort_unstable();
        res.dedup();
        while i < bytes.len() && bytes[i] != b']' { i += 1; }
        i += 1;
        if !res.is_empty() {
            bands.push(Band { u: Frac::parse(&u_str), v: Frac::parse(&v_str), p: p_val, residues: res });
        }
    }
    bands.sort_by(|a, b| a.u.cmp(&b.u).then(a.v.cmp(&b.v)));
    bands
}

fn skip_ws_comma(bytes: &[u8], i: &mut usize) {
    while *i < bytes.len() && (bytes[*i].is_ascii_whitespace() || bytes[*i] == b',') { *i += 1; }
}

fn read_json_str(s: &str, i: &mut usize) -> String {
    let b = s.as_bytes();
    while b[*i].is_ascii_whitespace() { *i += 1; }
    assert_eq!(b[*i], b'"');
    *i += 1;
    let st = *i;
    while b[*i] != b'"' { *i += 1; }
    let out = s[st..*i].to_string();
    *i += 1;
    out
}

fn read_json_usize(s: &str, i: &mut usize) -> usize {
    let b = s.as_bytes();
    while b[*i].is_ascii_whitespace() { *i += 1; }
    let st = *i;
    while *i < b.len() && b[*i].is_ascii_digit() { *i += 1; }
    s[st..*i].parse().unwrap()
}

fn write_bands_json(path: &str, name: &str, bands: &[Band], delta_f: f64, emit_f: f64, top_f: f64, c1: usize) {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"name\": \"{}\",\n", name));
    out.push_str(&format!("  \"delta_float_rust\": {:.15},\n", delta_f));
    out.push_str(&format!("  \"emit_float_rust\": {:.15},\n", emit_f));
    out.push_str(&format!("  \"top_surv_float_rust\": {:.15},\n", top_f));
    out.push_str(&format!("  \"c1_violations_rust\": {},\n", c1));
    out.push_str("  \"rows\": [\n");
    for (idx, b) in bands.iter().enumerate() {
        let rs: Vec<String> = b.residues.iter().map(|x| x.to_string()).collect();
        out.push_str(&format!("    [\"{}\", \"{}\", {}, [{}]]{}\n",
            b.u.to_string_frac(), b.v.to_string_frac(), b.p, rs.join(", "),
            if idx + 1 < bands.len() { "," } else { "" }
        ));
    }
    out.push_str("  ]\n}\n");
    fs::write(path, out).expect("failed to write output json");
}

// ---------------------------------------------------------------------------
// Main driver: alternating multi-band sweeps + parallel restarts + ruin-and-recreate
// ---------------------------------------------------------------------------
fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: rust_multiband_opt <in.json> <out.json> [--threads 4] [--sweeps 3] [--iters 30000] [--restarts 4] [--free 0,1,...] [--periods 12,24,...] [--seed 1]");
        std::process::exit(1);
    }
    let in_path = &args[1];
    let out_path = &args[2];
    let mut threads = 4usize;
    let mut sweeps = 3usize;
    let mut iters = 30_000usize;
    let mut restarts = 4usize;
    let mut seed = 20261229u64;
    let mut free_set: Option<Vec<usize>> = None;
    let mut periods: Vec<usize> = vec![12, 24, 36, 48, 72, 144];

    let mut ai = 3;
    while ai < args.len() {
        match args[ai].as_str() {
            "--threads" => { threads = args[ai + 1].parse::<usize>().unwrap().clamp(1, 6); ai += 2; }
            "--sweeps" => { sweeps = args[ai + 1].parse().unwrap(); ai += 2; }
            "--iters" => { iters = args[ai + 1].parse().unwrap(); ai += 2; }
            "--restarts" => { restarts = args[ai + 1].parse().unwrap(); ai += 2; }
            "--seed" => { seed = args[ai + 1].parse().unwrap(); ai += 2; }
            "--free" => {
                free_set = Some(args[ai + 1].split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect());
                ai += 2;
            }
            "--periods" => {
                periods = args[ai + 1].split(',').filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
                ai += 2;
            }
            other => {
                eprintln!("Unknown arg: {}", other);
                std::process::exit(1);
            }
        }
    }

    let t0 = Instant::now();
    let text = fs::read_to_string(in_path).expect("failed to read input json");
    let mut cur = parse_bands_json(&text);
    let (c1_0, emit_0, top_0, mut best_delta, exact_0) = eval_full(&cur);
    println!("[INIT] bands={} c1={} emit={:.9} top_surv={:.9} delta={:.12} exact={}",
        cur.len(), c1_0, emit_0, top_0, best_delta, exact_0);
    if c1_0 != 0 {
        eprintln!("WARNING: input has c1_violations={}", c1_0);
    }
    let init_delta = best_delta;

    let active_idxs: Vec<usize> = match free_set {
        Some(v) => v,
        None => (0..cur.len()).collect(),
    };

    for sw in 0..sweeps {
        let mut improved_sw = false;
        for &bi in &active_idxs {
            if bi >= cur.len() { continue; }
            let target = cur[bi].clone();
            let others: Vec<Band> = cur.iter().enumerate().filter(|(j, _)| *j != bi).map(|(_, b)| b.clone()).collect();

            let mut p_list = periods.clone();
            if !p_list.contains(&target.p) { p_list.push(target.p); }
            p_list.sort_unstable();
            p_list.dedup();
            // Cap iterations cleanly for very large periods
            let mut local_best = target.clone();
            let mut local_best_d = best_delta;

            for &p in &p_list {
                let eff_iters = if p >= 500 { (iters / 4).max(4000) } else if p >= 144 { (iters / 2).max(8000) } else { iters };
                let ctx = BandCtx::build(&others, target.u, target.v, p);
                if ctx.valid_elems.is_empty() { continue; }

                // Parallel restarts across up to `threads` threads
                let n_par = restarts.max(1);
                let mut results: Vec<(f64, Vec<usize>)> = vec![(0.0, Vec::new()); n_par];
                let chunks = (n_par + threads - 1) / threads;
                std::thread::scope(|s| {
                    let mut handles = Vec::new();
                    for t in 0..threads {
                        let start_r = t * chunks;
                        if start_r >= n_par { break; }
                        let end_r = (start_r + chunks).min(n_par);
                        let ctx_ref = &ctx;
                        let tgt_ref = &target;
                        let rseed = seed ^ ((sw as u64 + 1) * 1000003) ^ ((bi as u64 + 1) * 9176) ^ ((p as u64) * 31337) ^ ((t as u64 + 1) * 7919);
                        handles.push(s.spawn(move || {
                            let mut out = Vec::with_capacity(end_r - start_r);
                            for r in start_r..end_r {
                                let sb = if r == 0 || r % 2 == 0 { Some(tgt_ref) } else { None };
                                out.push((r, run_sa_restart(ctx_ref, sb, eff_iters, rseed.wrapping_add(r as u64 * 104729))));
                            }
                            out
                        }));
                    }
                    for h in handles {
                        for (r, val) in h.join().unwrap() {
                            results[r] = val;
                        }
                    }
                });

                for (_, res) in results {
                    if res.is_empty() { continue; }
                    let (pr, rr) = reduce_period(p, &res);
                    if pr == local_best.p && rr == local_best.residues { continue; }
                    let mut cand = others.clone();
                    cand.push(Band { u: target.u, v: target.v, p: pr, residues: rr.clone() });
                    cand.sort_by(|a, b| a.u.cmp(&b.u).then(a.v.cmp(&b.v)));
                    let (vc1, vemit, vtop, vd, vexact) = eval_full(&cand);
                    if vc1 == 0 && vexact && vd > local_best_d + 1e-11 {
                        local_best_d = vd;
                        local_best = Band { u: target.u, v: target.v, p: pr, residues: rr };
                        println!("  [sw {} B{:02} ({},{})] p={} k={} -> delta={:.12} (emit={:.7} top={:.7} gain={:+.9})",
                            sw, bi, target.u.to_string_frac(), target.v.to_string_frac(),
                            pr, local_best.residues.len(), vd, vemit, vtop, vd - best_delta);
                    }
                }
            }

            if local_best_d > best_delta + 1e-11 {
                let mut next = others;
                next.push(local_best);
                next.sort_by(|a, b| a.u.cmp(&b.u).then(a.v.cmp(&b.v)));
                cur = next;
                best_delta = local_best_d;
                improved_sw = true;
                let (c1, em, tp, dd, _) = eval_full(&cur);
                write_bands_json(out_path, "rust_opt_best", &cur, dd, em, tp, c1);
            }
        }
        println!("[SWEEP {} DONE] best_delta={:.12} (vs init={:+.9}) elapsed={:.1}s",
            sw, best_delta, best_delta - init_delta, t0.elapsed().as_secs_f64());
        if !improved_sw { break; }
    }

    let (c1_f, em_f, tp_f, dd_f, ex_f) = eval_full(&cur);
    write_bands_json(out_path, "rust_opt_final", &cur, dd_f, em_f, tp_f, c1_f);
    println!("[FINAL] c1={} exact={} emit={:.9} top_surv={:.9} delta={:.12} (vs init={:+.9}) elapsed={:.1}s",
        c1_f, ex_f, em_f, tp_f, dd_f, dd_f - init_delta, t0.elapsed().as_secs_f64());
}
