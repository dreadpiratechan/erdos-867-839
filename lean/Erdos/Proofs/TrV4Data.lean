import Erdos.Proofs.IntervalCert

/-! # Generated Tight Interval-Row Certificate Data (tr_B5_left_FREE.json)
    delta = 100043/181440 = 0.551383377425
    rows = 20 (split = 12, Jmax = 7, max_p = 2160, max_jp = 6048)
    D_del = 111 (T1 = 93, T2 = 18)
    Upgrade A (tele): disc = 67.8889, tele_floor = 0.9505, total = 68.8394 <= 69
    C_tele = 180 (vs naive 190), N_tail = 130117 -/

namespace Erdos867TrV4
open Erdos867Interval

def rows : List Row := [
  ⟨1, 8, 2, 15, 24, 7, 0x209249⟩,
  ⟨2, 15, 4, 25, 12, 3, 0x241⟩,
  ⟨4, 25, 1, 6, 24, 6, 0x816110⟩,
  ⟨1, 6, 8, 45, 36, 10, 0x110c30186⟩,
  ⟨8, 45, 1, 5, 24, 5, 0x49048⟩,
  ⟨1, 5, 1, 4, 1, 1, 0x1⟩,
  ⟨1, 4, 4, 15, 864, 303, 0xc081f18e20631f02078810231881f18e204081e2078e388103c7038e38e207c6300638e381c7030238e3818f020408e31f02310230238181f18c08e31f03038818811881f18e204081e3038e388103c7038e38c018c6300638e381c7810238e3c0c7020408e31f0231881023⟩,
  ⟨4, 15, 5, 18, 720, 228, 0xd16e0804020e086e0eca40b00204a4086e0eca04a40a04a4086e0eca04a40a04a4086e0ec20e0804020e086e0ed16e0804020e086e0eca04a40a04a4086e0eca04a40a04a4086e0ec06e0804020e086e0eca04a40a04a0486e0e⟩,
  ⟨5, 18, 3, 10, 144, 46, 0xca04a40a04a4086e0eca40a40a04a4086e0e⟩,
  ⟨3, 10, 1, 3, 12, 6, 0xd16⟩,
  ⟨1, 3, 2, 5, 3, 2, 0x6⟩,
  ⟨2, 5, 1, 2, 2, 1, 0x1⟩,
  ⟨1, 2, 8, 15, 1728, 1333, 0x5f5ffe7f55eb73d79ff3f79daf55fcfff5f57bbf3ff9ff3ded7bfe7f55ef7bd7bbf3ff9ff77f56bff5f57bd7bd7bbf3ffd7d5ef5f9fd7bd7bd7bd7bbf7755ef7bddfbbf7bd7bd7bd7f3f5ef5fd7df9fbbd7bd7bd7f5f7ad5fddff3ff9fbbd7bdef55fcffbd6ff9ff3df9fbbd7f5f7e7f55eb73df9ff3d79daf55fcfdf5fd7bbf3f79ff3fed7bfe7f55ef7bd7bbf3ff9ff77f56bdf5fd7bd7bd7bbf3ffd7d5ef5f9fd7bd7bd7bdfbbf77bdef7bddfbbf7bd7bd7bd7f3f5ef57d7ff9fbbd7bd7bd5f5fdaf5fddff3ff9fbbd7bdef55fcffbd6f79ff3ff9fbbd⟩,
  ⟨8, 15, 5, 9, 1440, 1190, 0xdbefb6d7edffdffff7ffefd7cffdf6d7efd6ddef77dfedffdffff7fdef7fdffdf6d7efd6ddeff7dded7fdfeff7fdef7fdffdf6d7efd6ddeff7dded7fdfeff7fdef7fdffdf6d7efd6df6fe7d7edffdffff7ffefd7cffdf6d7efd6dbefb6d7edffdffff7ffefd7cffdf6d7efd6ddeff7dded7fdfeff7fdef7fdffdf6d7efd6ddeff7dded7fdfeff7fdef7fdffdf6d7efd6dfeff6d7edffdffff7ffefd7cffdf6d7efd6ddeff7dded7fdfeff7fdeff7ddfdf6d7efd6⟩,
  ⟨5, 9, 3, 5, 288, 238, 0xddeff7dded7fdfeff7fdef7fdffdf6d7efd6ddef77dfed7fdfeff7fdef7fdffdf6d7efd6⟩,
  ⟨3, 5, 4, 5, 3, 2, 0x6⟩,
  ⟨4, 5, 5, 6, 2160, 1552, 0xb9bbbbb3bbbbbbbb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbbb9bbbbbabbbbbbbb3bbbbbbbbabbbbb9b3bbbbbbbbbbbb3bbabbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbab3bbb9bbbbbbbbbbbabb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbb3bbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbbb9bbbbb3bbbbbbbb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbbb9b3bbbbbbbbbbbb3bbabbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbab3bbb9bbbbbbbbbbbbb339bbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbbb9bbbbbabbbbbbbb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbb⟩,
  ⟨5, 6, 9, 10, 216, 160, 0xbabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3bbbbbbbbbbbbbb⟩,
  ⟨9, 10, 14, 15, 36, 25, 0xb9bbbbb3b⟩,
  ⟨14, 15, 1, 1, 252, 169, 0xb9bbb3b3bb9abbbb3bb9bbbbb33b9bbbab3bb9bbbbb3bb93bbbb3ab9bbbbb3b⟩
]

def discBounds : List (Nat × Nat) := [
  (20, 15),
  (15, 0),
  (24, 24),
  (6, 64),
  (10, 30),
  (0, 0),
  (6225, 2856),
  (2832, 3288),
  (214, 508),
  (6, 12),
  (0, 2),
  (1, 0),
  (2667, 11920),
  (5470, 5840),
  (666, 780),
  (0, 2),
  (4896, 5312),
  (200, 248),
  (34, 23),
  (322, 311)
]

def splitIdx : Nat := 12
def jMax : Nat := 7
def delBound : Nat := 111
def rhoNum : Nat := 100043
def rhoDen : Nat := 181440
def teleCeil : Nat := 69
def constC : Nat := 180
def tailThreshold : Nat := 130117

theorem rows_len_ok : rows.length = 20 := by decide
theorem discBounds_len_ok : discBounds.length = 20 := by decide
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
private theorem pureRow_11 : pureRow 11 = true := by decide

theorem pure_ok : checkPureRows rows splitIdx jMax = true := by
  unfold checkPureRows
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  change pureRow i = true
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
    simp [splitIdx] at hi; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact pureRow_11
theorem disc_all_ok : (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by decide
theorem type1_card_ok : (type1List rows splitIdx jMax).length = 93 := by decide
theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide
theorem type2_card_ok : (type2List rows splitIdx jMax).length = 18 := by decide

end Erdos867TrV4
