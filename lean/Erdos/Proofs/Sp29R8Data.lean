import Erdos.Proofs.IntervalCert

/-! # Generated Tight Interval-Row Certificate Data (r8_sp29_b3l_p48.json)
    delta = 599677/1088640 ≈ 0.550849684009
    rows = 23 (split = 12, Jmax = 7, max_p = 2160, p_cap = 8192) -/

namespace Erdos867Sp29R8
open Erdos867Interval

def rows : List Row := [
  ⟨1, 8, 29, 216, 24, 7, 0x209249⟩,
  ⟨29, 216, 1, 6, 12, 3, 0x241⟩,
  ⟨1, 6, 8, 45, 48, 10, 0x184010030d02⟩,
  ⟨8, 45, 1, 5, 24, 5, 0x241240⟩,
  ⟨1, 5, 29, 144, 12, 3, 0x209⟩,
  ⟨29, 144, 1, 4, 1, 1, 0x1⟩,
  ⟨1, 4, 29, 108, 48, 27, 0x1fc7f18e38e3⟩,
  ⟨29, 108, 5, 18, 720, 219, 0xa060ec06e0ec20e0804020ec06e0ec2060804020e086e0ec204a40a04a04a060ec204a40a04a04a6e0ec204a40a060ec20e0ec20e0c0a04a40a6e0ec2060804020e086e0ec204a40a04a04a060ec204a40a04a40a6e0ec204a4⟩,
  ⟨5, 18, 3, 10, 72, 18, 0x4020e000e0ec20e08⟩,
  ⟨3, 10, 1, 3, 24, 12, 0xd16e0e⟩,
  ⟨1, 3, 29, 72, 3, 2, 0x6⟩,
  ⟨29, 72, 1, 2, 2, 1, 0x1⟩,
  ⟨1, 2, 8, 15, 288, 199, 0xee555ef555ef7bd7bd7bd7bdef555ef555cf7ad79d7bd7bdef555ef555ef6bd79d73d79d⟩,
  ⟨8, 15, 29, 54, 288, 189, 0xcf5556f555e77bc7bd5bd7b5ef5556f545ef5bd7b57b57b5ef455ed555e77b57b57bc7bd⟩,
  ⟨29, 54, 5, 9, 1440, 1196, 0xdfeff7f76fd6dfeff6d7efd6df7fe7d7efffdffff7ff6fd6dfeff6d7efd6df7ff7f7efffdffff7ff6fd7cfedf6d7efd6df7ff7fdef7fdfeff7fd6ff7ddeff7d7efd6df7ff7fdef7fdfeff7fd6ff7ddef76d7efd6df7ff7fdef7fdfeff7f76fd6df6fe7d7efd6df7fe7d7efdfdfeff7fd6f77dfef76d7efd6df7ff7f7efffdffff7ff6fd7cfedf6d7efd6df7ff7fdef7fdfeff7fd6ff7ddeff7d7efd6df7ff7fdef7fdfeff7fd6f77dfef76d7efd6df7ff7fdef7f⟩,
  ⟨5, 9, 3, 5, 144, 122, 0xdffff7ff6fd7dfeff7d7efd6df7fe7d7efff⟩,
  ⟨3, 5, 29, 48, 48, 36, 0xdbefb6d7efd6⟩,
  ⟨29, 48, 2, 3, 48, 30, 0xdb6db6d36d96⟩,
  ⟨2, 3, 29, 36, 3, 2, 0x6⟩,
  ⟨29, 36, 5, 6, 2160, 1533, 0xbbb9bbbbabbbbbbbbb9bb3b8bbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbb3b99bbbbabbbbbbbbb9b9bbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbb9bbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbb8bbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbabb9bbbbabbbbbbbb99bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb8bbbbabbbbbbbbb9b9bbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbb9bbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbb8bbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbabb9bbbbabbbbbbbb99bbbbabbbbbb⟩,
  ⟨5, 6, 9, 10, 4, 3, 0xb⟩,
  ⟨9, 10, 203, 216, 72, 52, 0xb9bbbbb3bbbbbbbbbb⟩,
  ⟨203, 216, 1, 1, 504, 352, 0xb9bbb3b3bbbabbbbbbb9bbbbb33bbbbbabbbb9bbbbb3bbb3bbbbbab9bbbbb3bbbbbb3bbbb9abbbb3bbbbbbbbb3b9bbbab3bbbbbbbbbbb93bbbb3abbbbbbbbb⟩
]

def discBounds : List (Nat × Nat) := [
  (20, 15),
  (15, 0),
  (36, 118),
  (25, 15),
  (12, 3),
  (0, 0),
  (153, 60),
  (2943, 3246),
  (72, 306),
  (24, 36),
  (0, 2),
  (1, 0),
  (993, 760),
  (603, 648),
  (6988, 6704),
  (438, 252),
  (36, 72),
  (54, 36),
  (0, 2),
  (4278, 6867),
  (2, 1),
  (48, 100),
  (552, 1048)
]

def splitIdx : Nat := 12
def jMax : Nat := 7
def rhoNum : Nat := 599677
def rhoDen : Nat := 1088640

theorem rows_len_ok : rows.length = 23 := by decide
theorem discBounds_len_ok : discBounds.length = 23 := by decide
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
theorem type1_card_ok : (type1List rows splitIdx jMax).length = 83 := by decide
theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide
theorem type2_card_ok : (type2List rows splitIdx jMax).length = 14 := by decide

end Erdos867Sp29R8
