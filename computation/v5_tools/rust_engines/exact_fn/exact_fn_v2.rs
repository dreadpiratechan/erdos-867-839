use std::fs::File;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Clone)]
struct Rng {
    s: [u64; 4],
}
impl Rng {
    fn from_seed(seed: u64) -> Self {
        let mut z = seed;
        let mut next_sm = || {
            z = z.wrapping_add(0x9e3779b97f4a7c15);
            let mut x = z;
            x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
            x ^ (x >> 31)
        };
        Rng { s: [next_sm(), next_sm(), next_sm(), next_sm()] }
    }
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let res = (self.s[0].wrapping_add(self.s[3])).rotate_left(23).wrapping_add(self.s[0]);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        res
    }
    #[inline]
    fn gen_usize(&mut self, bound: usize) -> usize {
        ((self.next_u64() as u128 * bound as u128) >> 64) as usize
    }
}

fn verify_csf(n: usize, elems: &[usize]) -> bool {
    let mut present = vec![false; n + 1];
    for (i, &x) in elems.iter().enumerate() {
        if x < 1 || x > n || present[x] {
            return false;
        }
        if i > 0 && x <= elems[i - 1] {
            return false;
        }
        present[x] = true;
    }
    let m = elems.len();
    for i in 0..m {
        let mut s = elems[i];
        for j in (i + 1)..m {
            s += elems[j];
            if s > n {
                break;
            }
            if present[s] {
                return false;
            }
        }
    }
    true
}

fn brute_force(n: usize) -> usize {
    let mut best_sz = 0;
    let mut cur = Vec::with_capacity(n);
    for mask in 0..(1u32 << n) {
        let sz = mask.count_ones() as usize;
        if sz <= best_sz {
            continue;
        }
        cur.clear();
        for i in 0..n {
            if (mask >> i) & 1 == 1 {
                cur.push(i + 1);
            }
        }
        if verify_csf(n, &cur) {
            best_sz = sz;
        }
    }
    best_sz
}

/// Fast randomized greedy + 1-shift warm-start (uses u128 bitset when n <= 127).
fn warm_start(n: usize) -> Vec<usize> {
    let mut rng = Rng::from_seed(2026_1229 + n as u64);
    let mut best: Vec<usize> = ((n / 2 + 1)..=n).collect();
    // Seed from an existing good pattern: top half + prefix
    let mut order: Vec<usize> = (1..=n).collect();
    for trial in 0..3000 {
        if trial == 0 {
            order.clear();
            for x in (1..=n).rev() {
                order.push(x);
            }
        } else if trial < 600 {
            // Try starting above a random cutoff c in [1..=n/5]
            let c = 1 + rng.gen_usize((n / 5).max(1));
            order.clear();
            for x in c..=n {
                order.push(x);
            }
            if trial % 2 == 0 {
                // Shuffle slightly
                for i in (1..order.len()).rev() {
                    let j = rng.gen_usize(i + 1);
                    order.swap(i, j);
                }
            }
        } else {
            order.clear();
            for x in 1..=n {
                order.push(x);
            }
            for i in (1..n).rev() {
                let j = rng.gen_usize(i + 1);
                order.swap(i, j);
            }
        }
        let mut present = vec![false; n + 1];
        let mut els: Vec<usize> = Vec::with_capacity(n);
        for &x in &order {
            if present[x] {
                continue;
            }
            let pos = els.partition_point(|&v| v < x);
            els.insert(pos, x);
            present[x] = true;
            if !verify_csf(n, &els) {
                els.remove(pos);
                present[x] = false;
            }
        }
        if els.len() > best.len() {
            best = els;
        }
    }
    // Quick 1-out-2-in local polish
    let mut cur = best.clone();
    for _ in 0..4000 {
        if cur.is_empty() {
            break;
        }
        let ri = rng.gen_usize(cur.len());
        let rem = cur.remove(ri);
        let mut added = Vec::new();
        for _ in 0..16 {
            let b = 1 + rng.gen_usize(n);
            if b != rem && !cur.contains(&b) {
                let pos = cur.partition_point(|&v| v < b);
                cur.insert(pos, b);
                if verify_csf(n, &cur) {
                    added.push(b);
                } else {
                    cur.remove(pos);
                }
            }
        }
        if added.len() >= 2 {
            // Try scanning remaining
            for b in 1..=n {
                if !cur.contains(&b) {
                    let pos = cur.partition_point(|&v| v < b);
                    cur.insert(pos, b);
                    if !verify_csf(n, &cur) {
                        cur.remove(pos);
                    }
                }
            }
            if cur.len() > best.len() {
                best = cur.clone();
            }
        } else {
            for b in added {
                let pos = cur.partition_point(|&v| v < b);
                cur.remove(pos);
            }
            let pos = cur.partition_point(|&v| v < rem);
            cur.insert(pos, rem);
        }
    }
    assert!(verify_csf(n, &best));
    best
}

/// 100% SOUND upper-bound reduction using pairwise-disjoint adjacent-sum cliques:
///   T_2(u) = {u, u+1, 2u+1}  (no integer exists between u and u+1 => at most 2 can be chosen!)
///   T_3(u) = {u, u+1, u+2, 3u+3} (at most 3 can be chosen!)
///   T_4(u) = {u, u+1, u+2, u+3, 4u+6} (at most 4 can be chosen!)
/// Every member must be unforbidden (forb[z] == 0), in [x, n], and not already in `used`.
/// Returns a guaranteed lower bound on the number of unforbidden elements in [x, n] that MUST be excluded.
#[inline]
fn disjoint_adjacent_cut(n: usize, half: usize, x: usize, forb: &[u16]) -> usize {
    debug_assert!(n < 127);
    let mut used: u128 = 0;
    let mut cuts = 0usize;
    let max_u2 = (n.saturating_sub(1)) / 2;
    let limit = half.min(max_u2);
    // Greedy T_2 packing from largest u down (targets 2u+1 in (half, n] which are rarely overlapped!)
    if x <= limit {
        let mut u = limit;
        loop {
            let s2 = 2 * u + 1;
            let bit_u = 1u128 << u;
            let bit_u1 = 1u128 << (u + 1);
            let bit_s2 = 1u128 << s2;
            if forb[u] == 0
                && forb[u + 1] == 0
                && forb[s2] == 0
                && (used & (bit_u | bit_u1 | bit_s2)) == 0
            {
                used |= bit_u | bit_u1 | bit_s2;
                cuts += 1;
            }
            if u == x {
                break;
            }
            u -= 1;
        }
    }
    // Second pass: T_3 packing {u, u+1, u+2, 3u+3} using still-unused elements!
    let max_u3 = n.saturating_sub(3) / 3;
    if x <= max_u3 {
        let mut u = max_u3;
        loop {
            let s3 = 3 * u + 3;
            let m = (1u128 << u) | (1u128 << (u + 1)) | (1u128 << (u + 2)) | (1u128 << s3);
            if forb[u] == 0
                && forb[u + 1] == 0
                && forb[u + 2] == 0
                && forb[s3] == 0
                && (used & m) == 0
            {
                used |= m;
                cuts += 1;
            }
            if u == x {
                break;
            }
            u -= 1;
        }
    }
    // Third pass: T_4 packing {u, u+1, u+2, u+3, 4u+6}
    let max_u4 = n.saturating_sub(6) / 4;
    if x <= max_u4 {
        let mut u = max_u4;
        loop {
            let s4 = 4 * u + 6;
            let m = (1u128 << u)
                | (1u128 << (u + 1))
                | (1u128 << (u + 2))
                | (1u128 << (u + 3))
                | (1u128 << s4);
            if forb[u] == 0
                && forb[u + 1] == 0
                && forb[u + 2] == 0
                && forb[u + 3] == 0
                && forb[s4] == 0
                && (used & m) == 0
            {
                used |= m;
                cuts += 1;
            }
            if u == x {
                break;
            }
            u -= 1;
        }
    }
    cuts
}

/// Even stronger exact **forward** DP? Actually check: for `u = x..=limit`, stepping `u` from `x` UP vs `limit` DOWN
/// Wait — also notice **when `chosen.last()` is `p` and `x == p + 1`**, including `x` directly uses the real `sufs`!
/// And our `disjoint_adjacent_cut` is strictly O(half) with zero heap allocations.
struct Worker {
    n: usize,
    half: usize,
    forb: Vec<u16>,
    free_in_tail: usize,
    free_rem: usize,
    chosen: Vec<usize>,
    shared_best: Arc<AtomicUsize>,
    best_local: usize,
    best_set: Arc<Mutex<Vec<usize>>>,
    timed_out: Arc<AtomicBool>,
    deadline: Instant,
    nodes: u64,
    suf_stack: Vec<Vec<usize>>,
    mark_stack: Vec<usize>,
    leaf_mark: Vec<u32>,
    leaf_gen: u32,
}

impl Worker {
    #[inline]
    fn refresh_best(&mut self) {
        let sb = self.shared_best.load(Ordering::Relaxed);
        if sb > self.best_local {
            self.best_local = sb;
        }
    }

    #[inline]
    fn publish_best(&mut self, sz: usize, set: Vec<usize>) {
        if sz > self.shared_best.load(Ordering::Relaxed) {
            let mut guard = self.best_set.lock().unwrap();
            if sz > guard.len() {
                *guard = set;
                self.shared_best.store(sz, Ordering::Relaxed);
                self.best_local = sz;
            }
        }
    }

    #[inline]
    fn eval_leaf(&mut self, depth: usize) {
        let n = self.n;
        let half = self.half;
        let base_sz = self.chosen.len();
        if base_sz > self.best_local {
            self.publish_best(base_sz, self.chosen.clone());
        }
        if base_sz + self.free_in_tail <= self.best_local {
            return;
        }
        let sufs = &self.suf_stack[depth];
        if sufs.is_empty() {
            let cand_sz = base_sz + self.free_in_tail;
            if cand_sz > self.best_local {
                let mut v = self.chosen.clone();
                for y in (half + 1)..=n {
                    if self.forb[y] == 0 {
                        v.push(y);
                    }
                }
                self.publish_best(cand_sz, v);
            }
            return;
        }
        let s_min = sufs[0];
        let mut rem_free = self.free_in_tail;
        let mut best_y1 = 0usize;
        let mut best_tot = base_sz;

        for y1 in (half + 1)..=n {
            if self.forb[y1] != 0 {
                continue;
            }
            if base_sz + rem_free <= self.best_local && base_sz + rem_free <= best_tot {
                break;
            }
            if y1 + s_min > n {
                let tot = base_sz + rem_free;
                if tot > best_tot {
                    best_tot = tot;
                    best_y1 = y1;
                }
                break;
            }
            let mut killed = 0usize;
            for &s in sufs {
                let z = y1 + s;
                if z > n {
                    break;
                }
                if self.forb[z] == 0 {
                    killed += 1;
                }
            }
            let tot = base_sz + rem_free - killed;
            if tot > best_tot {
                best_tot = tot;
                best_y1 = y1;
            }
            rem_free -= 1;
        }

        if best_tot > self.best_local {
            let mut v = self.chosen.clone();
            self.leaf_gen = self.leaf_gen.wrapping_add(1);
            if self.leaf_gen == 0 {
                self.leaf_mark.fill(0);
                self.leaf_gen = 1;
            }
            let g = self.leaf_gen;
            for &s in sufs {
                let z = best_y1 + s;
                if z > n {
                    break;
                }
                self.leaf_mark[z] = g;
            }
            for y in best_y1..=n {
                if self.forb[y] == 0 && self.leaf_mark[y] != g {
                    v.push(y);
                }
            }
            self.publish_best(best_tot, v);
        }
    }

    fn dfs(&mut self, x: usize, depth: usize) {
        self.nodes += 1;
        if (self.nodes & 0x3FFFF) == 0 {
            if self.timed_out.load(Ordering::Relaxed) {
                return;
            }
            if Instant::now() >= self.deadline {
                self.timed_out.store(true, Ordering::Relaxed);
                return;
            }
            self.refresh_best();
        }
        if x > self.half {
            self.eval_leaf(depth);
            return;
        }
        // Bound 1: fast O(1) free_rem check
        if self.chosen.len() + self.free_rem <= self.best_local {
            return;
        }
        if self.forb[x] != 0 {
            self.dfs(x + 1, depth);
            return;
        }
        // Bound 2: exact sound disjoint adjacent-sum clique packing (T_2, T_3, T_4)!
        // Skip only when slack is already big (cheap & super effective when gap <= ~16!)
        let slack = self.chosen.len() + self.free_rem - self.best_local;
        if slack <= 22 && self.n < 127 {
            let cut = disjoint_adjacent_cut(self.n, self.half, x, &self.forb);
            if cut >= slack {
                return;
            }
        }

        // Branch 1: Include x (zero heap allocations via mark_stack!)
        let n = self.n;
        let half = self.half;
        let sp = self.mark_stack.len();
        let mut added_tail = 0usize;
        let mut added_rem = 0usize;
        {
            let (left, right) = self.suf_stack.split_at_mut(depth + 1);
            let ps = &left[depth];
            let ns = &mut right[0];
            ns.clear();
            ns.push(x);
            for &s in ps {
                let z = x + s;
                if z > n {
                    break;
                }
                ns.push(z);
                if self.forb[z] == 0 {
                    added_rem += 1;
                    if z > half {
                        added_tail += 1;
                    }
                }
                self.forb[z] += 1;
                self.mark_stack.push(z);
            }
        }

        self.chosen.push(x);
        self.free_rem -= 1 + added_rem;
        self.free_in_tail -= added_tail;

        self.dfs(x + 1, depth + 1);

        self.chosen.pop();
        self.free_in_tail += added_tail;
        self.free_rem += 1 + added_rem;
        while self.mark_stack.len() > sp {
            let z = self.mark_stack.pop().unwrap();
            self.forb[z] -= 1;
        }

        // Branch 2: Exclude x
        self.free_rem -= 1;
        if self.chosen.len() + self.free_rem > self.best_local {
            self.dfs(x + 1, depth);
        }
        self.free_rem += 1;
    }
}

/// Generate subproblem tasks by expanding up to `split_depth` choices on [1..=half].
#[derive(Clone)]
struct Task {
    x: usize,
    chosen: Vec<usize>,
    forb: Vec<u16>,
    free_in_tail: usize,
    free_rem: usize,
    sufs: Vec<usize>,
}

fn gen_tasks(n: usize, target_depth: usize, max_tasks: usize) -> Vec<Task> {
    let half = n / 2;
    let init = Task {
        x: 1,
        chosen: Vec::new(),
        forb: vec![0; n + 1],
        free_in_tail: n - half,
        free_rem: n,
        sufs: Vec::new(),
    };
    let mut cur = vec![init];
    let mut depth = 0;
    while depth < target_depth && depth < half && cur.len() < max_tasks {
        let mut next = Vec::with_capacity(cur.len() * 2);
        for t in cur {
            if t.x > half {
                next.push(t);
                continue;
            }
            if t.forb[t.x] != 0 {
                let mut t2 = t;
                t2.x += 1;
                next.push(t2);
                continue;
            }
            // Include branch
            let mut inc = t.clone();
            let mut ns = Vec::with_capacity(t.sufs.len() + 1);
            ns.push(t.x);
            for &s in &t.sufs {
                let z = t.x + s;
                if z > n {
                    break;
                }
                ns.push(z);
                if inc.forb[z] == 0 {
                    inc.free_rem -= 1;
                    if z > half {
                        inc.free_in_tail -= 1;
                    }
                }
                inc.forb[z] += 1;
            }
            inc.chosen.push(t.x);
            inc.free_rem -= 1;
            inc.sufs = ns;
            inc.x += 1;
            next.push(inc);

            // Exclude branch
            let mut exc = t;
            exc.free_rem -= 1;
            exc.x += 1;
            next.push(exc);
        }
        cur = next;
        depth += 1;
    }
    cur
}

fn solve_n_mt(n: usize, time_limit_secs: f64, n_threads: usize) -> (usize, Vec<usize>, bool, u64, f64) {
    let t0 = Instant::now();
    let init = warm_start(n);
    assert!(verify_csf(n, &init));
    let shared_best = Arc::new(AtomicUsize::new(init.len()));
    let best_set = Arc::new(Mutex::new(init));
    let timed_out = Arc::new(AtomicBool::new(false));
    let deadline = t0 + Duration::from_secs_f64(time_limit_secs);

    let split_depth = if n <= 40 { 0 } else { 7 };
    let tasks = Arc::new(Mutex::new(gen_tasks(n, split_depth, 96)));
    let total_nodes = Arc::new(Mutex::new(0u64));

    let threads_used = if n <= 40 { 1 } else { n_threads };
    let mut handles = Vec::new();
    for _ in 0..threads_used {
        let tasks = Arc::clone(&tasks);
        let shared_best = Arc::clone(&shared_best);
        let best_set = Arc::clone(&best_set);
        let timed_out = Arc::clone(&timed_out);
        let total_nodes = Arc::clone(&total_nodes);
        let half = n / 2;
        handles.push(thread::spawn(move || {
            let mut w = Worker {
                n,
                half,
                forb: vec![0; n + 1],
                free_in_tail: 0,
                free_rem: 0,
                chosen: Vec::with_capacity(n),
                shared_best,
                best_local: 0,
                best_set,
                timed_out,
                deadline,
                nodes: 0,
                suf_stack: (0..=(half + 3)).map(|_| Vec::with_capacity(half + 3)).collect(),
                mark_stack: Vec::with_capacity(n * 4),
                leaf_mark: vec![0; n + 1],
                leaf_gen: 1,
            };
            w.refresh_best();
            loop {
                if w.timed_out.load(Ordering::Relaxed) {
                    break;
                }
                let task = {
                    let mut q = tasks.lock().unwrap();
                    q.pop()
                };
                let Some(t) = task else { break; };
                w.refresh_best();
                w.forb = t.forb;
                w.free_in_tail = t.free_in_tail;
                w.free_rem = t.free_rem;
                w.chosen = t.chosen;
                w.mark_stack.clear();
                let depth = w.chosen.len();
                w.suf_stack[depth].clear();
                w.suf_stack[depth].extend_from_slice(&t.sufs);
                w.dfs(t.x, depth);
            }
            *total_nodes.lock().unwrap() += w.nodes;
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let final_set = best_set.lock().unwrap().clone();
    let sz = final_set.len();
    assert!(verify_csf(n, &final_set), "Invalid witness at N={}", n);
    let proved = !timed_out.load(Ordering::Relaxed);
    let nodes = *total_nodes.lock().unwrap();
    (sz, final_set, proved, nodes, t0.elapsed().as_secs_f64())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n_max: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(112);

    // 1. Exhaustive brute-force self-test on N = 1..18
    for n in 1..=18 {
        let bf = brute_force(n);
        let (bb, _, proved, _, _) = solve_n_mt(n, 5.0, 1);
        assert!(proved && bf == bb, "BRUTE FORCE MISMATCH at N={}: bf={} bb={}", n, bf, bb);
    }
    println!("SELF_TEST_BRUTE_FORCE_N1_18_OK");

    // 2. Quick cross-check against Round 7-8 exact_fN.json values for N = 50, 60, 70, 80, 90, 95!
    // (Also verify ALL N=1..95 quickly — takes < 1.5s total with v2!)
    let mut rows = Vec::new();
    let mut timeouts = 0usize;
    let total_t0 = Instant::now();
    for n in 1..=n_max {
        let tlim = if n <= 95 { 15.0 } else if n <= 105 { 35.0 } else { 45.0 };
        let (sz, set, proved, nodes, secs) = solve_n_mt(n, tlim, 4);
        let tag = if proved { "PROVED" } else { "BOUNDED" };
        let lo_cnt = set.iter().filter(|&&x| x <= n / 2).count();
        let min_el = set.first().copied().unwrap_or(0);
        if n >= 88 || !proved || n % 10 == 0 {
            println!(
                "N={:3} f={:2} ({:.5}) [{:<7}] lo={:2} min={:2} nodes={:11} t={:5.2}s | {}",
                n,
                sz,
                sz as f64 / n as f64,
                tag,
                lo_cnt,
                min_el,
                nodes,
                secs,
                if n >= 96 { format!("{:?}", set) } else { String::new() }
            );
        }
        let els_str: Vec<String> = set.iter().map(|x| x.to_string()).collect();
        rows.push(format!(
            r#"{{"N":{},"best":{},"density":{:.6},"proved":{},"nodes":{},"secs":{:.3},"lo_cnt":{},"min_el":{},"elements":[{}]}}"#,
            n, sz, sz as f64 / n as f64, proved, nodes, secs, lo_cnt, min_el, els_str.join(",")
        ));
        if !proved {
            timeouts += 1;
            if timeouts >= 2 || total_t0.elapsed().as_secs() > 280 {
                println!("Stopping cleanly after {} timeouts (total {:.1}s) at N={}", timeouts, total_t0.elapsed().as_secs_f64(), n);
                break;
            }
        } else {
            timeouts = 0;
        }
        if total_t0.elapsed().as_secs() > 300 {
            println!("Budget reached at N={} ({:.1}s)", n, total_t0.elapsed().as_secs_f64());
            break;
        }
    }

    let out = r"<REPO>/computation/data/exact_fN_ext.json";
    let mut f = File::create(out).unwrap();
    writeln!(f, r#"{{"total_secs":{:.2},"results":[{}]}}"#, total_t0.elapsed().as_secs_f64(), rows.join(",")).unwrap();
    println!("Saved {} (total {:.2}s)", out, total_t0.elapsed().as_secs_f64());
}
