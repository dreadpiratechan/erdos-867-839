import Erdos.Proofs.IntervalCert

/-! # Generated Tight Interval-Row Certificate Data (sp29_tr_b0_b2l.json)
    delta = 3596333/6531840 = 0.550584980649
    rows = 22 (split = 11, Jmax = 7, max_p = 2592, max_jp = 6048)
    D_del = 94 (T1 = 80, T2 = 14)
    Upgrade A (tele): disc = 66.1767, tele_floor = 1.1366, total = 67.3134 <= 68
    C_tele = 162 (vs naive 173), N_tail = 276933 -/

namespace Erdos867Sp29
open Erdos867Interval

def rows : List Row := [
  ⟨1, 8, 29, 216, 24, 7, 0x209249⟩,
  ⟨29, 216, 1, 6, 12, 3, 0x241⟩,
  ⟨1, 6, 8, 45, 36, 10, 0x110c30186⟩,
  ⟨8, 45, 1, 5, 24, 5, 0x241240⟩,
  ⟨1, 5, 29, 144, 3, 1, 0x1⟩,
  ⟨29, 144, 1, 4, 1, 1, 0x1⟩,
  ⟨1, 4, 29, 108, 864, 308, 0xc081f18e20631f03038818811881f18e204081e2078e388103c7038e38c018c7038e38e381c7030238e3c08f020408e31f0231881023c081f50a10a15f02078810231881f18e204081e3038e388103c7038e38e381c7c08e38e381c7030238e3c08f020408e31f0231023023⟩,
  ⟨29, 108, 3, 10, 72, 18, 0x4020e000e0ec20e08⟩,
  ⟨3, 10, 1, 3, 72, 36, 0xd16c2ed16c2ed16e0e⟩,
  ⟨1, 3, 29, 72, 3, 2, 0x6⟩,
  ⟨29, 72, 1, 2, 2, 1, 0x1⟩,
  ⟨1, 2, 8, 15, 1728, 1330, 0x5f5ffe7f55eb73d79ff3f79daf55fcfdf5fd7bbf3f79ff3fed7bfe7f55ef7bd7bbf3ff9ff77f56bff5f57bd7bd7bbf3ffd7d5ef5f9fd7bd7bd7bdfbbf77bdef5fddd3bd7bd7bd7bd7f3f5ef5fd7df9fbbd7bd7bd5f5ffad5fddff3ff9fbbd7bdef55fcffbd6f79ff3ff9fbbd5f5ffe7f55bbf3ef9ff3ef9fbb55fcfff5f57bbf3ff9ff3ded7bfe7f55ef7bd7bbf3ff9ff77f56bdf5fd7bd7bd7bbf3ffd7d5ef5f9fd7bd7bd7bd7b9777f5ef55ddfbbd7bd7bd7bd7f3f5ef5fd7df9fbbd7bd7bd5f5ffad5fddff3ff9fbbd7bdef55fcffbd6ff9ff3df9fbbd⟩,
  ⟨8, 15, 29, 54, 1728, 1267, 0x5f5ff67f55e77bc7bfd3f7b5ef55f4fdedfd5bff377b7f37ef6bfe5f55e77b57b7f3ef9fdf7f56bf75f57bc7bd5bff37fd7d56f5edfd5bd7b57b5fb3ff6bded5fdf57b57b57bc7bd5f7f56f57df5f9efbd5bd7b55f5ff2d5edffd3ff97fb57b5ef45fcdfbde77b7f37f9efbd5f5ff67f55b3f3ef9fd3ef97bb55f4ffe5f55bff37f97fb5ef6bfe5f55e77b57b7f3ef9fdf7f56bd7df57bc7bd5bff37fd7d56f5edfd5bd7b57b57b57f6f5ed55dd7fb57b57bc7bd5f7f56f57df5f9efbd5bd7b55f5ff2d5edffd3ff97fb57b5ef45fcdfbde7f97fb5f9efbd⟩,
  ⟨29, 54, 3, 5, 144, 122, 0xdffff7ff6fd7dfeff7d7efd6df7fe7d7efff⟩,
  ⟨3, 5, 29, 48, 144, 101, 0xdb6fb6df6ed6dbedb6df6e96dbefb6d3edd6⟩,
  ⟨29, 48, 2, 3, 144, 90, 0xdb6db6db6c96db6db6db6c96db6db6d36d96⟩,
  ⟨2, 3, 3, 4, 3, 2, 0x6⟩,
  ⟨3, 4, 29, 36, 2592, 1726, 0xdb6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db65b6db6db6db6db6db6db6db4db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6⟩,
  ⟨29, 36, 5, 6, 60, 43, 0xbbb9bbbbabbbbbb⟩,
  ⟨5, 6, 9, 10, 4, 3, 0xb⟩,
  ⟨9, 10, 203, 216, 72, 52, 0xb9bbbbb3bbbbbbbbbb⟩,
  ⟨203, 216, 1, 1, 504, 352, 0xb9bbb3b3bbbabbbbbbb9bbbbb33bbbbbabbbb9bbbbb3bbb3bbbbbab9bbbbb3bbbbbb3bbbb9abbbb3bbbbbbbbb3b9bbbab3bbbbbbbbbbb93bbbb3abbbbbbbbb⟩
]

def discBounds : List (Nat × Nat) := [
  (20, 15),
  (15, 0),
  (6, 64),
  (25, 15),
  (2, 0),
  (0, 0),
  (5324, 5344),
  (72, 306),
  (72, 108),
  (0, 2),
  (1, 0),
  (5614, 8992),
  (8547, 6368),
  (438, 252),
  (184, 179),
  (234, 108),
  (0, 2),
  (2712, 4006),
  (58, 57),
  (2, 1),
  (48, 100),
  (552, 1048)
]

def splitIdx : Nat := 11
def jMax : Nat := 7
def delBound : Nat := 94
def rhoNum : Nat := 3596333
def rhoDen : Nat := 6531840
def teleCeil : Nat := 68
def constC : Nat := 162
def tailThreshold : Nat := 276933

theorem rows_len_ok : rows.length = 22 := by decide
theorem discBounds_len_ok : discBounds.length = 22 := by decide
theorem valid_ok : checkRowsValid rows splitIdx jMax = true := by decide
private def pureRow (i : Nat) : Bool :=
  let ri := rows.getD i defaultRow
  (List.range (jMax - 1)).all fun dj =>
    let j := dj + 2
    let ti := windowSumsMask ri.bits ri.p j
    let pi := projMod ti (j * ri.p)
    (List.range rows.length).all fun k =>
      let rk := rows.getD k defaultRow
      if decide (j * ri.un * rk.vd < rk.vn * ri.ud) &&
         decide (rk.un * ri.vd < j * ri.vn * rk.ud) then
        let g := Nat.gcd (j * ri.p) rk.p
        (pi g &&& projMod rk.bits rk.p g) == 0
      else true

private theorem pureRow_0 : pureRow 0 = true := by decide
private theorem pureRow_1 : pureRow 1 = true := by decide
private theorem pureRow_2 : pureRow 2 = true := by decide
private theorem pureRow_3 : pureRow 3 = true := by decide
private theorem pureRow_4 : pureRow 4 = true := by decide
private theorem pureRow_5 : pureRow 5 = true := by decide
private theorem pureRow_6 : pureRow 6 = true := by decide
private theorem pureRow_7 : pureRow 7 = true := by decide
private theorem pureRow_8 : pureRow 8 = true := by decide
private theorem pureRow_9 : pureRow 9 = true := by decide
private theorem pureRow_10 : pureRow 10 = true := by decide

theorem pure_ok : checkPureRows rows splitIdx jMax = true := by
  unfold checkPureRows
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  change pureRow i = true
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
    simp [splitIdx] at hi; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pureRow_0
  · exact pureRow_1
  · exact pureRow_2
  · exact pureRow_3
  · exact pureRow_4
  · exact pureRow_5
  · exact pureRow_6
  · exact pureRow_7
  · exact pureRow_8
  · exact pureRow_9
  · exact pureRow_10
theorem disc_all_ok : (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by decide
theorem type1_card_ok : (type1List rows splitIdx jMax).length = 80 := by decide
theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide
theorem type2_card_ok : (type2List rows splitIdx jMax).length = 14 := by decide

end Erdos867Sp29
