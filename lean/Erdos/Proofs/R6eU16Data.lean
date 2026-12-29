import Erdos.Proofs.IntervalCert

/-! # Generated Tight Interval-Row Certificate Data (r6e_u16_best.json)
    delta = 941/1728 ≈ 0.544560185185
    rows = 17 (split = 10, Jmax = 5, max_p = 216, p_cap = 1024) -/

namespace Erdos867R6eU16
open Erdos867Interval

def rows : List Row := [
  ⟨1, 6, 3, 16, 36, 10, 0x110c30186⟩,
  ⟨3, 16, 1, 5, 12, 5, 0x455⟩,
  ⟨1, 5, 1, 4, 1, 1, 0x1⟩,
  ⟨1, 4, 4, 15, 108, 42, 0xa1ba1b0a10a1b0bb0b0ba0183a1⟩,
  ⟨4, 15, 9, 32, 108, 42, 0x2ec2e860c02c2e86e86c284286c⟩,
  ⟨9, 32, 3, 10, 36, 7, 0x444404044⟩,
  ⟨3, 10, 1, 3, 12, 6, 0xc2e⟩,
  ⟨1, 3, 3, 8, 3, 2, 0x6⟩,
  ⟨3, 8, 2, 5, 2, 1, 0x2⟩,
  ⟨2, 5, 1, 2, 2, 1, 0x1⟩,
  ⟨1, 2, 8, 15, 216, 170, 0x6fdf6d6fdf69f7efdff7efdf2df7ed6df7edf7ad6ffdff7efd6bdf⟩,
  ⟨8, 15, 9, 16, 216, 170, 0x7ed6df7ed6f9f7efdff7fedf3ed6fdf6d6fdf69f7efdff7efdf2df⟩,
  ⟨9, 16, 3, 5, 72, 61, 0xfefefefbefefefeebe⟩,
  ⟨3, 5, 2, 3, 24, 14, 0xdb6c96⟩,
  ⟨2, 3, 3, 4, 3, 2, 0x6⟩,
  ⟨3, 4, 4, 5, 48, 34, 0xeaeeeeaeeeee⟩,
  ⟨4, 5, 1, 1, 4, 3, 0xb⟩
]

def discBounds : List (Nat × Nat) := [
  (6, 64),
  (9, 6),
  (0, 0),
  (360, 72),
  (264, 198),
  (39, 30),
  (6, 18),
  (0, 2),
  (0, 1),
  (1, 0),
  (358, 618),
  (376, 600),
  (84, 61),
  (30, 20),
  (0, 2),
  (8, 74),
  (2, 1)
]

def splitIdx : Nat := 10
def jMax : Nat := 5
def rhoNum : Nat := 941
def rhoDen : Nat := 1728

theorem rows_len_ok : rows.length = 17 := by decide
theorem discBounds_len_ok : discBounds.length = 17 := by decide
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

theorem pure_ok : checkPureRows rows splitIdx jMax = true := by
  unfold checkPureRows
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  change pureRow i = true
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
    simp [splitIdx] at hi; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
theorem disc_all_ok : (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by decide
theorem type1_card_ok : (type1List rows splitIdx jMax).length = 41 := by decide
theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide
theorem type2_card_ok : (type2List rows splitIdx jMax).length = 3 := by decide

end Erdos867R6eU16
