/-!
# Pure-`Init` Certificate Definitions & Kernel-Fast Binary-Tree Checkers

ZERO Mathlib imports, ZERO `WellFounded.fix`, ZERO `set_option maxRecDepth`.
Every loop uses balanced binary splitting (`fuel ≤ 14` covers `p ≤ 16384`) and pure `Nat`
arithmetic so `C15dData.lean` compiles and kernel-checks (`by decide`, NO `native_decide`)
in seconds!
-/

namespace Erdos867Interval

structure Row where
  un : Nat
  ud : Nat
  vn : Nat
  vd : Nat
  p : Nat
  k : Nat
  bits : Nat
  deriving Repr, DecidableEq

def defaultRow : Row := ⟨0, 1, 0, 1, 1, 0, 0⟩

/-- Count of `x ∈ {1, ..., m}` with `bits.testBit (x % p) = true`. -/
def prefMod (bits p : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => prefMod bits p m + if bits.testBit ((m + 1) % p) then 1 else 0

/-- Count of `x ∈ {lo + 1, ..., lo + len}` with `bits.testBit (x % p) = true`. -/
def prefRange (bits p lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => prefRange bits p lo len + if bits.testBit ((lo + len + 1) % p) then 1 else 0

/-- Balanced binary-tree `Nat`-only discrepancy checker (max recursion depth `fuel`,
supports `len ≤ 2^fuel`). Checks `∀ j ∈ [lo, lo + len)`:
  `k * j ≤ p * (c0 + prefRange bits p lo (j - lo)) + loBd` and
  `p * (c0 + prefRange bits p lo (j - lo)) ≤ k * j + hiBd`,
and returns `(ok, prefRange bits p lo len)`. -/
def checkDiscTree (bits p k loBd hiBd : Nat) : Nat → Nat → Nat → Nat → Bool × Nat
  | 0, _, _, _ => (false, 0)
  | _ + 1, _, 0, _ => (true, 0)
  | _ + 1, lo, 1, c0 =>
    let ok := decide (k * lo ≤ p * c0 + loBd) && decide (p * c0 ≤ k * lo + hiBd)
    let bit := if bits.testBit ((lo + 1) % p) then 1 else 0
    (ok, bit)
  | fuel + 1, lo, len, c0 =>
    let half := len / 2
    let rL := checkDiscTree bits p k loBd hiBd fuel lo half c0
    if !rL.1 then (false, 0)
    else
      let rR := checkDiscTree bits p k loBd hiBd fuel (lo + half) (len - half) (c0 + rL.2)
      (rR.1, rL.2 + rR.2)

/-- Top-level `O(p)` discrepancy check using `fuel = 15` (covers `p ≤ 32768`).
Note: `dLo ≤ p * prefMod(j) - k * j ≤ dHi` with `dLo = -loBd`, `dHi = hiBd`. -/
def checkDisc (bits p k loBd hiBd : Nat) : Bool :=
  let res := checkDiscTree bits p k loBd hiBd 15 0 p 0
  decide (0 < p) && decide (p ≤ 16384) && res.1 && (res.2 == k)

/-- Balanced binary-tree collector over `[lo, lo + len)` (max depth `fuel`). -/
def collectRangeTree (f : Nat → Bool) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | _ + 1, lo, 1 => if f lo then [lo] else []
  | fuel + 1, lo, len =>
    let half := len / 2
    collectRangeTree f fuel lo half ++ collectRangeTree f fuel (lo + half) (len - half)

/-- Balanced binary-tree `Nat` OR-fold over bitmask `[0, len)` shifting only by `len/2`. -/
def projModTree (g : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _ + 1, _, _, 0 => 0
  | _ + 1, m, lo, 1 => if m &&& 1 == 1 then 1 <<< (lo % g) else 0
  | fuel + 1, m, lo, len =>
    if m == 0 then 0
    else
      let half := len / 2
      let maskLo := (1 <<< half) - 1
      projModTree g fuel (m &&& maskLo) lo half |||
      projModTree g fuel (m >>> half) (lo + half) (len - half)

/-- Extract sorted residues `r ∈ [0, p)` with `bits.testBit r = true` (max depth `15`). -/
def maskToList (bits p : Nat) : List Nat :=
  collectRangeTree (fun r => bits.testBit r) 15 0 p

/-- Even faster bit-splitting extractor (avoids `p` shifts on a `p`-bit `Nat`). -/
def maskToListTree : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | _ + 1, _, _, 0 => []
  | _ + 1, m, lo, 1 => if m &&& 1 == 1 then [lo] else []
  | fuel + 1, m, lo, len =>
    if m == 0 then []
    else
      let half := len / 2
      let maskLo := (1 <<< half) - 1
      maskToListTree fuel (m &&& maskLo) lo half ++
      maskToListTree fuel (m >>> half) (lo + half) (len - half)

/-- Balanced binary-tree OR-fold over `[lo, lo + len)` (max depth `fuel`, covers `len ≤ 2^(fuel-1)`). -/
def foldOrTree (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | _ + 1, lo, 1 => f lo
  | fuel + 1, lo, len =>
    let half := len / 2
    foldOrTree f fuel lo half ||| foldOrTree f fuel (lo + half) (len - half)

/-- Balanced binary tree of strictly sorted `Nat`s (size stored at each node for `O(log k)` lookup). -/
inductive NatTree where
  | empty
  | leaf (x : Nat)
  | node (sz : Nat) (l r : NatTree)

def NatTree.size : NatTree → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node sz _ _ => sz

def NatTree.getD : NatTree → Nat → Nat → Nat
  | .empty, _, d => d
  | .leaf x, i, d => if i == 0 then x else d
  | .node _ l r, i, d =>
    let ls := l.size
    if i < ls then l.getD i d else r.getD (i - ls) d

/-- Build a balanced `NatTree` of all `x ∈ [lo, lo + len)` with `m.testBit (x - lo) = true`. -/
def maskToTree : Nat → Nat → Nat → Nat → NatTree
  | 0, _, _, _ => .empty
  | _ + 1, _, _, 0 => .empty
  | _ + 1, m, lo, 1 => if m &&& 1 == 1 then .leaf lo else .empty
  | fuel + 1, m, lo, len =>
    if m == 0 then .empty
    else
      let half := len / 2
      let maskLo := (1 <<< half) - 1
      let l := maskToTree fuel (m &&& maskLo) lo half
      let r := maskToTree fuel (m >>> half) (lo + half) (len - half)
      match l, r with
      | .empty, r => r
      | l, .empty => l
      | l, r => .node (l.size + r.size) l r

/-- Cyclic `j`-term consecutive window sum residues of `bits` (period `p`) modulo `j * p`. -/
def windowSumsMask (bits p j : Nat) : Nat :=
  let tr := maskToTree 15 bits 0 p
  let k := tr.size
  if k == 0 then 0
  else
    let modOut := j * p
    foldOrTree (fun s =>
      let tot := (List.range j).foldl (fun sum t =>
        let idx := s + t
        let q := idx / k
        let r := idx - q * k
        sum + tr.getD r 0 + p * q) 0
      1 <<< (tot % modOut)) 15 0 k

/-- Project a bitmask mod `m` down modulo `g` (balanced binary split, max depth `15`). -/
def projMod (bits m g : Nat) : Nat :=
  if g == 0 then 0 else projModTree g 15 bits 0 m

/-- Check exact `(C1)` + top-half exclusion for ALL overlapping `(i, j, k)` triples. -/
def checkPureRows (rows : List Row) (split jMax : Nat) : Bool :=
  let n := rows.length
  (List.range split).all fun i =>
    let ri := rows.getD i defaultRow
    (List.range (jMax - 1)).all fun dj =>
      let j := dj + 2
      let ti := windowSumsMask ri.bits ri.p j
      let pi := projMod ti (j * ri.p)
      (List.range n).all fun k =>
        let rk := rows.getD k defaultRow
        if decide (j * ri.un * rk.vd < rk.vn * ri.ud) &&
           decide (rk.un * ri.vd < j * ri.vn * rk.ud) then
          let g := Nat.gcd (j * ri.p) rk.p
          (pi g &&& projMod rk.bits rk.p g) == 0
        else true

/-- Single-row basic validity check. -/
def rowValid (r : Row) : Bool :=
  decide (0 < r.ud) && decide (0 < r.vd) && decide (0 < r.p) &&
  decide (r.un * r.vd ≤ r.vn * r.ud) && decide (r.vn ≤ r.vd)

/-- Check exact chaining, positivity, lower bound `u₀ ≥ 1/(jMax+1)`, and split at `1/2`. -/
def checkRowsValid (rows : List Row) (split jMax : Nat) : Bool :=
  let n := rows.length
  decide (0 < split) && decide (split < n) && decide (0 < jMax) &&
  rows.all rowValid &&
  (let r0 := rows.getD 0 defaultRow
   let rLast := rows.getD (n - 1) defaultRow
   decide (r0.ud ≤ r0.un * (jMax + 1)) && (rLast.vn == rLast.vd)) &&
  (List.range (n - 1)).all (fun i =>
    let ri := rows.getD i defaultRow
    let ri1 := rows.getD (i + 1) defaultRow
    ri.vn * ri1.ud == ri1.un * ri.vd) &&
  (List.range split).all (fun i =>
    let ri := rows.getD i defaultRow
    decide (2 * ri.vn ≤ ri.vd)) &&
  (List.range (n - split)).all (fun di =>
    let ri := rows.getD (split + di) defaultRow
    decide (ri.ud ≤ 2 * ri.un))

/-- Is `(a, k, r)` a valid Type-1 cross-boundary triple with lower bound `< 1`? -/
def isType1 (rows : List Row) (a k r : Nat) : Bool :=
  let ra := rows.getD a defaultRow
  let ra1 := rows.getD (a + 1) defaultRow
  decide (1 ≤ r) && decide (r < k) &&
  decide ((k - r) * ra.un * ra1.ud + r * ra1.un * ra.ud < ra.ud * ra1.ud)

/-- Is `(a, k, r)` a valid Type-1 cross-boundary triple with lower bound `< 1/2`? -/
def isType1Half (rows : List Row) (a k r : Nat) : Bool :=
  let ra := rows.getD a defaultRow
  let ra1 := rows.getD (a + 1) defaultRow
  decide (1 ≤ r) && decide (r < k) &&
  decide (2 * ((k - r) * ra.un * ra1.ud + r * ra1.un * ra.ud) < ra.ud * ra1.ud)

/-- Enumerate all Type-1 triples `(a, k, r)` with `a < split`, `2 ≤ k ≤ jMax`, `1 ≤ r < k`. -/
def type1List (rows : List Row) (split jMax : Nat) : List (Nat × Nat × Nat) :=
  (List.range split).flatMap fun a =>
    (List.range (jMax - 1)).flatMap fun dk =>
      let k := dk + 2
      (List.range (k - 1)).filterMap fun dr =>
        let r := dr + 1
        if isType1 rows a k r then some (a, k, r) else none

/-- Enumerate all Type-1 triples `(a, k, r)` with lower bound `< 1/2`. -/
def type1HalfList (rows : List Row) (split jMax : Nat) : List (Nat × Nat × Nat) :=
  (List.range split).flatMap fun a =>
    (List.range (jMax - 1)).flatMap fun dk =>
      let k := dk + 2
      (List.range (k - 1)).filterMap fun dr =>
        let r := dr + 1
        if isType1Half rows a k r then some (a, k, r) else none

/-- First emitter row `c < split` with `rows[c].v > sNum / sDen`. -/
def uEffRow (rows : List Row) (split sNum sDen : Nat) : Row :=
  match (List.range split).find? (fun c =>
    let rc := rows.getD c defaultRow
    decide (sNum * rc.vd < rc.vn * sDen)) with
  | some c => rows.getD c defaultRow
  | none => defaultRow

/-- Numerator and denominator of the strict Type-1 lower bound for `t = (a, k, r)`. -/
def type1Bound (rows : List Row) (t : Nat × Nat × Nat) : Nat × Nat :=
  let (a, k, r) := t
  let ra := rows.getD a defaultRow
  let ra1 := rows.getD (a + 1) defaultRow
  ((k - r) * ra.un * ra1.ud + r * ra1.un * ra.ud, ra.ud * ra1.ud)

/-- Emit all Type-2 children `(t, k₂, pLeft)` of a Type-1-below-half triple `t`. -/
def type2ChildrenOf (rows : List Row) (split jMax : Nat) (t : Nat × Nat × Nat) :
    List ((Nat × Nat × Nat) × Nat × Nat) :=
  let (sNum, sDen) := type1Bound rows t
  let rc := uEffRow rows split sNum sDen
  (List.range (jMax - 1)).flatMap fun dk =>
    let k₂ := dk + 2
    (List.range (k₂ - 1)).filterMap fun dp =>
      let pLeft := dp + 1
      if decide (pLeft * rc.un * sDen + (k₂ - pLeft) * sNum * rc.ud < rc.ud * sDen)
      then some (t, k₂, pLeft)
      else none

/-- Verify that every Type-2 child of every Type-1-below-half triple has lower bound `≥ 1/2`
(so depth 2 is strictly empty). -/
def checkDepth1Only (rows : List Row) (split jMax : Nat) : Bool :=
  (type1HalfList rows split jMax).all fun t =>
    let (sNum, sDen) := type1Bound rows t
    let rc := uEffRow rows split sNum sDen
    (List.range (jMax - 1)).all fun dk =>
      let k₂ := dk + 2
      (List.range (k₂ - 1)).all fun dp =>
        let pLeft := dp + 1
        decide (rc.ud * sDen ≤ 2 * (pLeft * rc.un * sDen + (k₂ - pLeft) * sNum * rc.ud))

/-- Enumerate all Depth-1 Type-2 tuples `(t, k₂, pLeft)`. -/
def type2List (rows : List Row) (split jMax : Nat) : List ((Nat × Nat × Nat) × Nat × Nat) :=
  (type1HalfList rows split jMax).flatMap (type2ChildrenOf rows split jMax)

end Erdos867Interval
