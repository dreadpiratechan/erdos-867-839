import Mathlib.Data.Real.Basic
import Erdos.Proofs.IntervalDefs
import Erdos.Proofs.IntervalCover
import Erdos.Proofs.TrV3V4Data
import Erdos.Proofs.TrV3V4Tight

/-! # Pure-Lean O(rows) Checkpoint Cover for `tr_166729_302400` ([115,000 .. inf))
    Split one checkpoint per `private theorem` (default heartbeats, zero `set_option`, zero `native_decide`). -/

namespace Erdos867TrV3V4Cover

open Erdos867Interval Erdos867TrV3V4 Erdos867Cover

private theorem cover_seg {cur hi M N : ℕ}
    (hc : checkCoverChain rows delBound cur hi [M] = true)
    (h1 : cur ≤ N) (h2 : N ≤ hi) :
    ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
      (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  have hlen : discBounds.length = rows.length := by rw [discBounds_len_ok, rows_len_ok]
  have hcov : checkCoverChain rows ((type1List rows splitIdx jMax).length + (type2List rows splitIdx jMax).length) cur hi [M] = true := by
    rw [type1_card_ok, type2_card_ok]; exact hc
  exact checkCoverChain_sound hlen valid_ok pure_ok trv3v4_p_le trv3v4_jp_le disc_all_ok depth1_ok [M] cur hi hcov N h1 h2

private theorem cp_0 : checkCoverChain rows delBound 115000 115083 [114999] = true := by decide
private theorem cp_1 : checkCoverChain rows delBound 115084 115163 [115084] = true := by decide
private theorem cp_2 : checkCoverChain rows delBound 115164 115243 [115164] = true := by decide
private theorem cp_3 : checkCoverChain rows delBound 115244 115330 [115244] = true := by decide
private theorem cp_4 : checkCoverChain rows delBound 115331 115405 [115331] = true := by decide
private theorem cp_5 : checkCoverChain rows delBound 115406 115483 [115404] = true := by decide
private theorem cp_6 : checkCoverChain rows delBound 115484 115565 [115484] = true := by decide
private theorem cp_7 : checkCoverChain rows delBound 115566 115650 [115566] = true := by decide
private theorem cp_8 : checkCoverChain rows delBound 115651 115741 [115651] = true := by decide
private theorem cp_9 : checkCoverChain rows delBound 115742 115830 [115742] = true := by decide
private theorem cp_10 : checkCoverChain rows delBound 115831 115925 [115831] = true := by decide
private theorem cp_11 : checkCoverChain rows delBound 115926 116021 [115926] = true := by decide
private theorem cp_12 : checkCoverChain rows delBound 116022 116119 [116021] = true := by decide
private theorem cp_13 : checkCoverChain rows delBound 116120 116221 [116120] = true := by decide
private theorem cp_14 : checkCoverChain rows delBound 116222 116316 [116222] = true := by decide
private theorem cp_15 : checkCoverChain rows delBound 116317 116416 [116313] = true := by decide
private theorem cp_16 : checkCoverChain rows delBound 116417 116510 [116416] = true := by decide
private theorem cp_17 : checkCoverChain rows delBound 116511 116601 [116511] = true := by decide
private theorem cp_18 : checkCoverChain rows delBound 116602 116690 [116601] = true := by decide
private theorem cp_19 : checkCoverChain rows delBound 116691 116779 [116688] = true := by decide
private theorem cp_20 : checkCoverChain rows delBound 116780 116867 [116773] = true := by decide
private theorem cp_21 : checkCoverChain rows delBound 116868 116956 [116868] = true := by decide
private theorem cp_22 : checkCoverChain rows delBound 116957 117039 [116953] = true := by decide
private theorem cp_23 : checkCoverChain rows delBound 117040 117129 [117040] = true := by decide
private theorem cp_24 : checkCoverChain rows delBound 117130 117207 [117130] = true := by decide
private theorem cp_25 : checkCoverChain rows delBound 117208 117303 [117208] = true := by decide
private theorem cp_26 : checkCoverChain rows delBound 117304 117399 [117304] = true := by decide
private theorem cp_27 : checkCoverChain rows delBound 117400 117490 [117400] = true := by decide
private theorem cp_28 : checkCoverChain rows delBound 117491 117594 [117491] = true := by decide
private theorem cp_29 : checkCoverChain rows delBound 117595 117701 [117593] = true := by decide
private theorem cp_30 : checkCoverChain rows delBound 117702 117805 [117701] = true := by decide
private theorem cp_31 : checkCoverChain rows delBound 117806 117907 [117805] = true := by decide
private theorem cp_32 : checkCoverChain rows delBound 117908 118019 [117905] = true := by decide
private theorem cp_33 : checkCoverChain rows delBound 118020 118123 [118020] = true := by decide
private theorem cp_34 : checkCoverChain rows delBound 118124 118225 [118124] = true := by decide
private theorem cp_35 : checkCoverChain rows delBound 118226 118298 [118225] = true := by decide

theorem erdos867_trv3_exceeds_11_20_from_115000 :
    ∀ N : ℕ, 115000 ≤ N →
      ∃ A ⊆ Finset.Icc 1 N, Erdos867V2.ConsecutiveSumFree A ∧
        (11 / 20 : ℝ) * (N : ℝ) < (A.card : ℝ) := by
  intro N hN
  by_cases h0 : N ≤ 115083
  · exact cover_seg cp_0 (by omega) h0
  by_cases h1 : N ≤ 115163
  · exact cover_seg cp_1 (by omega) h1
  by_cases h2 : N ≤ 115243
  · exact cover_seg cp_2 (by omega) h2
  by_cases h3 : N ≤ 115330
  · exact cover_seg cp_3 (by omega) h3
  by_cases h4 : N ≤ 115405
  · exact cover_seg cp_4 (by omega) h4
  by_cases h5 : N ≤ 115483
  · exact cover_seg cp_5 (by omega) h5
  by_cases h6 : N ≤ 115565
  · exact cover_seg cp_6 (by omega) h6
  by_cases h7 : N ≤ 115650
  · exact cover_seg cp_7 (by omega) h7
  by_cases h8 : N ≤ 115741
  · exact cover_seg cp_8 (by omega) h8
  by_cases h9 : N ≤ 115830
  · exact cover_seg cp_9 (by omega) h9
  by_cases h10 : N ≤ 115925
  · exact cover_seg cp_10 (by omega) h10
  by_cases h11 : N ≤ 116021
  · exact cover_seg cp_11 (by omega) h11
  by_cases h12 : N ≤ 116119
  · exact cover_seg cp_12 (by omega) h12
  by_cases h13 : N ≤ 116221
  · exact cover_seg cp_13 (by omega) h13
  by_cases h14 : N ≤ 116316
  · exact cover_seg cp_14 (by omega) h14
  by_cases h15 : N ≤ 116416
  · exact cover_seg cp_15 (by omega) h15
  by_cases h16 : N ≤ 116510
  · exact cover_seg cp_16 (by omega) h16
  by_cases h17 : N ≤ 116601
  · exact cover_seg cp_17 (by omega) h17
  by_cases h18 : N ≤ 116690
  · exact cover_seg cp_18 (by omega) h18
  by_cases h19 : N ≤ 116779
  · exact cover_seg cp_19 (by omega) h19
  by_cases h20 : N ≤ 116867
  · exact cover_seg cp_20 (by omega) h20
  by_cases h21 : N ≤ 116956
  · exact cover_seg cp_21 (by omega) h21
  by_cases h22 : N ≤ 117039
  · exact cover_seg cp_22 (by omega) h22
  by_cases h23 : N ≤ 117129
  · exact cover_seg cp_23 (by omega) h23
  by_cases h24 : N ≤ 117207
  · exact cover_seg cp_24 (by omega) h24
  by_cases h25 : N ≤ 117303
  · exact cover_seg cp_25 (by omega) h25
  by_cases h26 : N ≤ 117399
  · exact cover_seg cp_26 (by omega) h26
  by_cases h27 : N ≤ 117490
  · exact cover_seg cp_27 (by omega) h27
  by_cases h28 : N ≤ 117594
  · exact cover_seg cp_28 (by omega) h28
  by_cases h29 : N ≤ 117701
  · exact cover_seg cp_29 (by omega) h29
  by_cases h30 : N ≤ 117805
  · exact cover_seg cp_30 (by omega) h30
  by_cases h31 : N ≤ 117907
  · exact cover_seg cp_31 (by omega) h31
  by_cases h32 : N ≤ 118019
  · exact cover_seg cp_32 (by omega) h32
  by_cases h33 : N ≤ 118123
  · exact cover_seg cp_33 (by omega) h33
  by_cases h34 : N ≤ 118225
  · exact cover_seg cp_34 (by omega) h34
  by_cases h35 : N ≤ 118298
  · exact cover_seg cp_35 (by omega) h35
  exact erdos867_trv3_c160_exceeds_11_20 N (by omega)

end Erdos867TrV3V4Cover
