// ver867: independent builder/checker for the #867 band construction.
// Written from the README paragraph + the JSON table only (no code from construct.py/search.py).
use std::env;
use std::fs;
use std::time::Instant;

// ---------- tiny JSON ----------
#[derive(Debug, Clone)]
enum Js {
    Num(i64),
    Str(String),
    Arr(Vec<Js>),
    Obj(Vec<(String, Js)>),
}
struct P<'a> {
    s: &'a [u8],
    i: usize,
}
impl<'a> P<'a> {
    fn ws(&mut self) {
        while self.i < self.s.len() && (self.s[self.i] as char).is_whitespace() {
            self.i += 1;
        }
    }
    fn val(&mut self) -> Js {
        self.ws();
        match self.s[self.i] {
            b'{' => {
                self.i += 1;
                let mut v = vec![];
                loop {
                    self.ws();
                    if self.s[self.i] == b'}' {
                        self.i += 1;
                        break;
                    }
                    if self.s[self.i] == b',' {
                        self.i += 1;
                        continue;
                    }
                    let k = match self.val() {
                        Js::Str(s) => s,
                        _ => panic!("key"),
                    };
                    self.ws();
                    assert!(self.s[self.i] == b':');
                    self.i += 1;
                    let x = self.val();
                    v.push((k, x));
                }
                Js::Obj(v)
            }
            b'[' => {
                self.i += 1;
                let mut v = vec![];
                loop {
                    self.ws();
                    if self.s[self.i] == b']' {
                        self.i += 1;
                        break;
                    }
                    if self.s[self.i] == b',' {
                        self.i += 1;
                        continue;
                    }
                    v.push(self.val());
                }
                Js::Arr(v)
            }
            b'"' => {
                self.i += 1;
                let st = self.i;
                while self.s[self.i] != b'"' {
                    self.i += 1;
                }
                let r = String::from_utf8(self.s[st..self.i].to_vec()).unwrap();
                self.i += 1;
                Js::Str(r)
            }
            _ => {
                let st = self.i;
                while self.i < self.s.len() && (self.s[self.i] == b'-' || self.s[self.i].is_ascii_digit()) {
                    self.i += 1;
                }
                Js::Num(std::str::from_utf8(&self.s[st..self.i]).unwrap().parse().unwrap())
            }
        }
    }
}
fn num(j: &Js) -> i64 {
    match j {
        Js::Num(x) => *x,
        _ => panic!("num"),
    }
}
fn get<'a>(j: &'a Js, k: &str) -> &'a Js {
    match j {
        Js::Obj(v) => &v.iter().find(|(a, _)| a == k).unwrap_or_else(|| panic!("missing {}", k)).1,
        _ => panic!("obj"),
    }
}

// ---------- table ----------
#[derive(Clone)]
struct Table {
    g: usize,
    q: usize,
    c0: usize,
    e: Vec<Vec<bool>>, // e[c][r], c in 0..g
}
fn load(path: &str) -> Table {
    let txt = fs::read_to_string(path).unwrap();
    let j = P { s: txt.as_bytes(), i: 0 }.val();
    let g = num(get(&j, "G")) as usize;
    let q = num(get(&j, "Q")) as usize;
    let c0 = num(get(&j, "c0")) as usize;
    let mut e = vec![vec![false; q]; g];
    if let Js::Arr(bands) = get(&j, "bands") {
        for b in bands {
            if let Js::Arr(b) = b {
                let lo = num(&b[0]) as usize;
                let hi = num(&b[1]) as usize;
                if let Js::Arr(rs) = &b[2] {
                    for c in lo..=hi {
                        for r in rs {
                            e[c][num(r) as usize] = true;
                        }
                    }
                }
            }
        }
    }
    Table { g, q, c0, e }
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

// T_j(E) over Z/(jQ): window sums of j cyclically-consecutive (extended) representatives
fn t_set(res: &[usize], q: usize, j: usize) -> Vec<bool> {
    let p = res.len();
    let mut t = vec![false; j * q];
    for s in 0..p {
        let mut sum = 0usize;
        for u in 0..j {
            let idx = s + u;
            sum += res[idx % p] + q * (idx / p);
        }
        t[sum % (j * q)] = true;
    }
    t
}

struct Cert {
    jmax: usize,
    pmod: usize,
    delta_num: i128,
    delta_den: i128,
    c1_triples: usize,
    c1_viol: usize,
    fk: Vec<Vec<bool>>, // indexed by k (only k>=g/2 filled)
}
fn certify(t: &Table) -> Cert {
    let g = t.g;
    let q = t.q;
    let half = g / 2;
    let mut jmax = 1;
    while (jmax + 1) * t.c0 < g {
        jmax += 1;
    }
    let mut l = 1u64;
    for j in 2..=jmax as u64 {
        l = l / gcd(l, j) * j;
    }
    let pmod = q * l as usize;
    let res: Vec<Vec<usize>> = (0..g).map(|c| (0..q).filter(|&r| t.e[c][r]).collect()).collect();
    let mut c1_triples = 0;
    let mut c1_viol = 0;
    let mut tj: Vec<Vec<Vec<bool>>> = vec![vec![]; g];
    for c in t.c0..half {
        if res[c].is_empty() {
            continue;
        }
        tj[c] = (0..=jmax).map(|j| if j >= 2 { t_set(&res[c], q, j) } else { vec![] }).collect();
    }
    for c in t.c0..half {
        if res[c].is_empty() {
            continue;
        }
        for j in 2..=jmax {
            for k in (j * c)..=(j * c + j - 1) {
                if k >= t.c0 && k < half {
                    c1_triples += 1;
                    for y in 0..j * q {
                        if tj[c][j][y] && t.e[k][y % q] {
                            c1_viol += 1;
                        }
                    }
                }
            }
        }
    }
    let mut fk: Vec<Vec<bool>> = vec![vec![]; g];
    let mut top = 0i128; // sum (P - |F_k|)
    for k in half..g {
        let mut f = vec![false; pmod];
        for j in 2..=jmax {
            let c = k / j;
            if c >= t.c0 && c < half && !res[c].is_empty() {
                for y in 0..pmod {
                    if tj[c][j][y % (j * q)] {
                        f[y] = true;
                    }
                }
            }
        }
        top += (pmod - f.iter().filter(|&&b| b).count()) as i128;
        fk[k] = f;
    }
    let mut em = 0i128;
    for c in 0..g {
        em += res[c].len() as i128;
    }
    // delta = (em*P + Q*top) / (G*Q*P)
    let num_ = em * pmod as i128 + q as i128 * top;
    let den = g as i128 * q as i128 * pmod as i128;
    let gg = {
        let (mut a, mut b) = (num_, den);
        while b != 0 {
            let r = a % b;
            a = b;
            b = r;
        }
        a
    };
    Cert { jmax, pmod, delta_num: num_ / gg, delta_den: den / gg, c1_triples, c1_viol, fk }
}

// number of windows of >=2 consecutive elements of the sorted list `a` with sum <= n that lie in the set
fn window_viol(a: &[u32], in_set: &[bool], n: u64) -> u64 {
    let mut v = 0;
    for i in 0..a.len() {
        let mut s = 0u64;
        for j in i..a.len() {
            s += a[j] as u64;
            if s > n {
                break;
            }
            if j > i && in_set[s as usize] {
                v += 1;
            }
        }
    }
    v
}
// literal interval form: every [lo,hi] with >=2 elements of the set; hi steps over all integers
fn literal_viol(in_set: &[bool], n: u64) -> u64 {
    let nn = n as usize;
    let mut lv = 0u64;
    for lo in 1..=nn {
        let mut cnt = 0u32;
        let mut sum = 0u64;
        let mut hi = lo;
        while hi <= nn {
            if in_set[hi] {
                cnt += 1;
                sum += hi as u64;
                if sum > n {
                    break;
                }
                if cnt >= 2 && in_set[sum as usize] {
                    lv += 1;
                }
            }
            hi += 1;
        }
    }
    lv
}

fn main() {
    let a: Vec<String> = env::args().collect();
    if a.len() < 3 {
        eprintln!("usage: csf <table.json> <m> [--withN] [--audit] [--literal-full] [--literal-A] [--wlong]");
        return;
    }
    let t = load(&a[1]);
    let m: u64 = a[2].parse().unwrap();
    let flag = |f: &str| a.iter().any(|x| x == f);
    let with_n = flag("--withN");
    let g = t.g as u64;
    let q = t.q as u64;
    let w = q * m;
    let n = g * w;
    let half = t.g / 2;
    let t0 = Instant::now();
    let cert = certify(&t);
    println!(
        "table G={} Q={} c0={} J={} P={} | C1 triples={} violations={} | delta={}/{} = {:.9}",
        t.g,
        t.q,
        t.c0,
        cert.jmax,
        cert.pmod,
        cert.c1_triples,
        cert.c1_viol,
        cert.delta_num,
        cert.delta_den,
        cert.delta_num as f64 / cert.delta_den as f64
    );
    println!("m={} w={} N={} P|w: {} withN={}", m, w, n, w % cert.pmod as u64 == 0, with_n);

    // ---- X_0 ----
    let in_x0 = |x: u64| -> bool {
        if x == n {
            return with_n;
        }
        if x == 0 || x > n {
            return false;
        }
        let k = (x / w) as usize;
        if k >= half {
            return true;
        }
        if k < t.c0 {
            return false;
        }
        t.e[k][(x % q) as usize]
    };
    let mut x0: Vec<u32> = Vec::new();
    for x in (t.c0 as u64 * w)..=n {
        if in_x0(x) {
            x0.push(x as u32);
        }
    }
    println!("|X0| = {}", x0.len());

    // ---- builder A: forward marking of window sums ----
    let mut rej = vec![false; (n + 1) as usize];
    let mut kept: Vec<u32> = Vec::with_capacity(x0.len());
    for &x in &x0 {
        if rej[x as usize] {
            continue;
        }
        kept.push(x);
        let len = kept.len();
        let mut s = x as u64;
        for l in 2..=len {
            s += kept[len - l] as u64;
            if s > n {
                break;
            }
            rej[s as usize] = true;
        }
    }
    drop(rej);
    // ---- builder B: prefix sums + one monotone pointer per window length ----
    let mut kept_b: Vec<u32> = Vec::with_capacity(x0.len());
    {
        let mut s: Vec<u64> = vec![0];
        let mut ptr = vec![0usize; 64];
        for &x in &x0 {
            let xx = x as u64;
            let nn = kept_b.len();
            let mut reject = false;
            for l in 2..=nn {
                if s[l] - s[0] > xx {
                    break;
                }
                while ptr[l] + l <= nn && s[ptr[l] + l] - s[ptr[l]] < xx {
                    ptr[l] += 1;
                }
                if ptr[l] + l <= nn && s[ptr[l] + l] - s[ptr[l]] == xx {
                    reject = true;
                    break;
                }
            }
            if !reject {
                kept_b.push(x);
                let last = *s.last().unwrap();
                s.push(last + xx);
            }
        }
    }
    println!("builder A |A| = {}   builder B |A| = {}   identical sets: {}", kept.len(), kept_b.len(), kept == kept_b);
    drop(kept_b);
    let na = kept.len() as i128;
    let lhs = 25200 * na - 13837 * n as i128;
    println!("25200*|A| - 13837*N = {}  => |A| - 13837N/25200 = {:.4}", lhs, lhs as f64 / 25200.0);

    // ---- checker C: post-hoc, prefix windows + membership bitmap ----
    let mut in_a = vec![false; (n + 1) as usize];
    for &x in &kept {
        in_a[x as usize] = true;
    }
    let mut winsum = vec![false; (n + 1) as usize];
    let mut viol = 0u64;
    let mut maxlen = 0usize;
    let mut first_viol: Option<(u32, usize, u64)> = None;
    for i in 0..kept.len() {
        let mut s = 0u64;
        for j in i..kept.len() {
            s += kept[j] as u64;
            if s > n {
                break;
            }
            if j > i {
                maxlen = maxlen.max(j - i + 1);
                winsum[s as usize] = true;
                if in_a[s as usize] {
                    viol += 1;
                    if first_viol.is_none() {
                        first_viol = Some((kept[i], j - i + 1, s));
                    }
                }
            }
        }
    }
    let mut maxviol = 0u64; // rejected x not a window sum (greedy maximality)
    let mut not_sub = 0u64;
    for &x in &x0 {
        if !in_a[x as usize] && !winsum[x as usize] {
            maxviol += 1;
        }
    }
    for &x in &kept {
        if !in_x0(x as u64) {
            not_sub += 1;
        }
    }
    let sorted = kept.windows(2).all(|p| p[0] < p[1]);
    println!(
        "CHECK: CSF violations (windows >=2, sum<=N) = {} {:?} | longest window with sum<=N = {} | A sorted/unique: {} | A subset X0: {} | rejected-not-window-sum (maximality) = {}",
        viol,
        first_viol,
        maxlen,
        sorted,
        not_sub == 0,
        maxviol
    );
    println!("time so far {:.1}s", t0.elapsed().as_secs_f64());

    // ---- negative controls: the checkers must flag broken sets ----
    if flag("--control") {
        // (1) A plus its smallest rejected X0 element that is a window sum
        let r = *x0.iter().find(|&&x| !in_a[x as usize] && winsum[x as usize]).unwrap();
        let mut a1 = kept.clone();
        a1.push(r);
        a1.sort();
        let mut s1 = in_a.clone();
        s1[r as usize] = true;
        println!(
            "CONTROL 1 (A + rejected element {}): window checker violations = {}, literal checker violations = {}",
            r,
            window_viol(&a1, &s1, n),
            literal_viol(&s1, n)
        );
        // (2) A minus one element (informational)
        let mut a2 = kept.clone();
        a2.remove(a2.len() / 3);
        let mut s2 = vec![false; (n + 1) as usize];
        for &x in &a2 {
            s2[x as usize] = true;
        }
        println!(
            "CONTROL 2 (A minus one element; informational - CSF is NOT closed under deletion, deleting can create new windows): window = {}, literal = {}",
            window_viol(&a2, &s2, n),
            literal_viol(&s2, n)
        );
        // (3) top half (N/2,N] union a few small elements 1,2,3: 1+2=3 violates
        let mut s3 = vec![false; (n + 1) as usize];
        let mut a3: Vec<u32> = vec![1, 2, 3];
        s3[1] = true;
        s3[2] = true;
        s3[3] = true;
        for x in (n / 2 + 1)..=n {
            s3[x as usize] = true;
            a3.push(x as u32);
        }
        println!("CONTROL 3 ({{1,2,3}} + top half, must NOT be CSF): window = {}, literal = {}", window_viol(&a3, &s3, n), literal_viol(&s3, n));
        // (4) pure top half (N/2,N], must be CSF
        let mut s4 = vec![false; (n + 1) as usize];
        let mut a4: Vec<u32> = vec![];
        for x in (n / 2 + 1)..=n {
            s4[x as usize] = true;
            a4.push(x as u32);
        }
        println!("CONTROL 4 ((N/2,N], must be CSF): window = {}, literal = {}", window_viol(&a4, &s4, n), literal_viol(&s4, n));
    }

    // ---- literal interval definition ----
    if flag("--literal-full") || flag("--literal-A") {
        let only_a = flag("--literal-A");
        let mut lv = 0u64;
        let mut pairs = 0u64;
        let nn = n as usize;
        for lo in 1..=nn {
            if only_a && !in_a[lo] {
                continue;
            }
            let mut cnt = 0u32;
            let mut sum = 0u64;
            let mut hi = lo;
            while hi <= nn {
                if in_a[hi] {
                    cnt += 1;
                    sum += hi as u64;
                    if sum > n {
                        break;
                    }
                    if cnt >= 2 {
                        pairs += 1;
                        if in_a[sum as usize] {
                            lv += 1;
                        }
                    }
                }
                hi += 1;
            }
        }
        println!(
            "LITERAL ({}): every interval [lo,hi] (hi stepping over ALL integers; early stop when sum>N) with >=2 elements: violations = {} ; (lo,hi) pairs with >=2 elements of A ending at an element of A = {} ; {:.1}s",
            if only_a { "lo in A only" } else { "all lo" },
            lv,
            pairs,
            t0.elapsed().as_secs_f64()
        );
    }

    // ---- audit of the proof's lemmas on this instance ----
    if flag("--audit") {
        let nk = kept.len();
        let cell = |x: u32| (x as u64 / w) as usize;
        let mut pos: Vec<u32> = vec![0; nk];
        {
            let mut j = 0usize;
            for (i, &v) in kept.iter().enumerate() {
                while x0[j] != v {
                    j += 1;
                }
                pos[i] = j as u32;
            }
        }
        // d[i]: pair (i,i+1) defect type 0 none, 1 T1, 2 T2
        let mut d = vec![0u8; nk.saturating_sub(1)];
        let (mut n1, mut n2) = (0u64, 0u64);
        for i in 0..nk.saturating_sub(1) {
            let (ca, cb) = (cell(kept[i]), cell(kept[i + 1]));
            if ca != cb {
                d[i] = 1;
                n1 += 1;
            } else if ca < half && pos[i + 1] - pos[i] > 1 {
                d[i] = 2;
                n2 += 1;
            }
        }
        let nn = (n + 1) as usize;
        let mut npure = vec![0u8; nn];
        let mut ndef = vec![0u8; nn];
        let mut wit_i = vec![0u32; nn];
        let mut wit_l = vec![0u8; nn];
        let wlong = flag("--wlong");
        let mut pure_bad_shape = 0u64;
        let mut pure_windows = 0u64;
        for i in 0..nk {
            let mut s = 0u64;
            let mut hasd = false;
            for j in i..nk {
                s += kept[j] as u64;
                if s > n {
                    break;
                }
                if j > i {
                    if d[j - 1] != 0 {
                        hasd = true;
                    }
                    let l = (j - i + 1) as u8;
                    let su = s as usize;
                    if hasd {
                        ndef[su] = ndef[su].saturating_add(1);
                    } else {
                        npure[su] = npure[su].saturating_add(1);
                        pure_windows += 1;
                        let c = cell(kept[i]);
                        if !(c < half && c >= t.c0 && cell(kept[j]) == c) {
                            pure_bad_shape += 1;
                        }
                    }
                    let better = wit_l[su] == 0 || (wlong && l > wit_l[su]) || (!wlong && l < wit_l[su]);
                    if better {
                        wit_l[su] = l;
                        wit_i[su] = i as u32;
                    }
                }
            }
        }
        println!(
            "AUDIT pairs: T1 = {} (bound G-1 = {}), T2 = {}; pure windows (no defect pair) = {}; pure windows not inside one emitter cell = {}",
            n1,
            t.g - 1,
            n2,
            pure_windows,
            pure_bad_shape
        );
        let mut pure_in_x0_emit = 0u64;
        let mut pure_top = 0u64;
        let mut pure_top_not_f = 0u64;
        for x in 1..=n as usize {
            if npure[x] == 0 {
                continue;
            }
            let k = (x as u64 / w) as usize;
            if k >= t.g {
                continue;
            }
            if k < half {
                if in_x0(x as u64) {
                    pure_in_x0_emit += 1;
                }
            } else {
                pure_top += 1;
                if !cert.fk[k][x % cert.pmod] {
                    pure_top_not_f += 1;
                }
            }
        }
        println!(
            "AUDIT Lemma3/C1: pure-window sums landing in X0 emitter cells = {} (must be 0); pure-window sums in top cells = {}, of which residue mod P NOT in F_k = {} (must be 0)",
            pure_in_x0_emit, pure_top, pure_top_not_f
        );
        let mut r_emit = 0u64;
        let mut r_emit_nowin = 0u64;
        let mut r_top = 0u64;
        let mut r_top_pure = 0u64;
        let mut r_top_defonly = 0u64;
        let mut r_top_defonly_in_f = 0u64;
        let mut surv_in_f = 0u64;
        let mut a_top = 0u64;
        for &x in x0.iter() {
            let xs = x as usize;
            let k = (x as u64 / w) as usize;
            let rejected = !in_a[xs];
            if k < half {
                if rejected {
                    r_emit += 1;
                    if npure[xs] == 0 && ndef[xs] == 0 {
                        r_emit_nowin += 1;
                    }
                }
            } else if k < t.g {
                let inf = cert.fk[k][xs % cert.pmod];
                if rejected {
                    r_top += 1;
                    if npure[xs] > 0 {
                        r_top_pure += 1;
                    } else {
                        r_top_defonly += 1;
                        if inf {
                            r_top_defonly_in_f += 1;
                        }
                    }
                } else {
                    a_top += 1;
                    if inf {
                        surv_in_f += 1;
                    }
                }
            }
        }
        println!(
            "AUDIT rejections: emitter-cell R_e = {} (without any window: {}); top rejected = {} [pure-window-explained {}, defect-only {} (of which residue in F_k {})]; top survivors with residue in F_k = {}; top kept = {}",
            r_emit, r_emit_nowin, r_top, r_top_pure, r_top_defonly, r_top_defonly_in_f, surv_in_f, a_top
        );
        // rho recursion on R_e
        let mut rho = vec![255u8; nn];
        let mut rho_bad = 0u64;
        let mut ycount = [0u64; 16];
        for &x in x0.iter() {
            let xs = x as usize;
            let k = (x as u64 / w) as usize;
            if k >= half || in_a[xs] {
                continue;
            }
            let wi = wit_i[xs] as usize;
            let wl = wit_l[xs] as usize;
            if wl == 0 {
                rho_bad += 1;
                continue;
            }
            let mut r: Option<u8> = None;
            let mut has_t1 = false;
            let mut has_def = false;
            for p in wi..wi + wl - 1 {
                if d[p] == 1 {
                    has_t1 = true;
                }
                if d[p] != 0 {
                    has_def = true;
                }
            }
            if !has_def {
                rho_bad += 1;
                continue;
            }
            if has_t1 {
                r = Some(0);
            } else {
                let mut best = 255u8;
                for p in wi..wi + wl - 1 {
                    if d[p] == 2 {
                        for q2 in (pos[p] + 1)..pos[p + 1] {
                            let y = x0[q2 as usize] as usize;
                            let ry = rho[y];
                            if ry < best {
                                best = ry;
                            }
                        }
                    }
                }
                if best != 255 {
                    r = Some(best + 1);
                } else {
                    rho_bad += 1;
                }
            }
            if let Some(rv) = r {
                rho[xs] = rv;
                ycount[(rv as usize).min(15)] += 1;
                if (xs as u64) < (2 + rv as u64) * t.c0 as u64 * w {
                    rho_bad += 1000000;
                }
            }
        }
        let mut pi = [0u64; 16];
        let mut gap_bad = 0u64;
        for p in 0..nk.saturating_sub(1) {
            if d[p] == 2 {
                let mut best = 255u8;
                for q2 in (pos[p] + 1)..pos[p + 1] {
                    let y = x0[q2 as usize] as usize;
                    if rho[y] < best {
                        best = rho[y];
                    }
                }
                if best == 255 {
                    gap_bad += 1;
                } else {
                    pi[(best as usize).min(15)] += 1;
                }
            }
        }
        let mm = (cert.jmax * (cert.jmax - 1) / 2) as u64;
        println!(
            "AUDIT rho (witness = {}): Y_i sizes {:?}; Pi_i sizes {:?}; rho_bad/undefined = {}; gap elems without rho = {}; M = {}",
            if wlong { "longest window" } else { "shortest window" },
            &ycount[..6],
            &pi[..6],
            rho_bad,
            gap_bad,
            mm
        );
        println!(
            "AUDIT checks: |Y_0| = {} <= M*T1 = {}; |Y_1| = {} <= M*|Pi_0| = {}; |Pi_0| <= |Y_0|: {}; |Pi_1| <= |Y_1|: {}",
            ycount[0],
            mm * n1,
            ycount[1],
            mm * pi[0],
            pi[0] <= ycount[0],
            pi[1] <= ycount[1]
        );
        let rdef_pref_pure = x0.iter().filter(|&&x| !in_a[x as usize] && npure[x as usize] == 0).count();
        println!(
            "AUDIT R_def (prefer pure witness) = {} ; K(proof) = {}",
            rdef_pref_pure,
            mm * (t.g as u64 - 1) * (1 + mm + mm * mm)
        );
        let mut top_f_total: i128 = 0;
        for k in half..t.g {
            top_f_total += (w as i128 / cert.pmod as i128) * cert.fk[k].iter().filter(|&&b| b).count() as i128;
        }
        let emit_total: i128 = (t.c0..half)
            .map(|c| (w as i128 / q as i128) * t.e[c].iter().filter(|&&b| b).count() as i128)
            .sum();
        let x0_no_n = emit_total + (n as i128) / 2;
        println!(
            "AUDIT counting identity: |X0 (no N)| formula = {} actual = {} ; sum_k (w/P)|F_k| = {} ; bound |X0| - |R_def| - sum = {} vs actual |A| = {}",
            x0_no_n,
            x0.len() - if with_n { 1 } else { 0 },
            top_f_total,
            x0_no_n - rdef_pref_pure as i128 - top_f_total,
            kept.len()
        );
    }
    println!("done in {:.1}s", t0.elapsed().as_secs_f64());
}
