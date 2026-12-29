import Erdos.Proofs.IntervalCert

/-! # Generated Tight Interval-Row Certificate Data (c15d_min.json)
    delta = 166379/302400 = 0.550195105820
    rows = 16 (split = 9, Jmax = 7, max_p = 1080, max_jp = 1008)
    D_del = 76 (T1 = 64, T2 = 12)
    Upgrade A (tele): disc = 32.5420, tele_floor = 1.0118, total = 33.5538 <= 34
    C_tele = 110 (vs naive 118), N_tail = 563797 -/

namespace Erdos867C15dV4
open Erdos867Interval

def rows : List Row := [
  ⟨1, 8, 2, 15, 72, 7, 0x8008008009008008⟩,
  ⟨2, 15, 1, 6, 12, 3, 0x241⟩,
  ⟨1, 6, 1, 5, 24, 5, 0x49048⟩,
  ⟨1, 5, 1, 4, 1, 1, 0x1⟩,
  ⟨1, 4, 4, 15, 144, 30, 0x209201209209201209209201240209201240⟩,
  ⟨4, 15, 3, 10, 144, 46, 0xca04a40a04a4086e0eca40a40a04a4086e0e⟩,
  ⟨3, 10, 1, 3, 12, 6, 0xd16⟩,
  ⟨1, 3, 2, 5, 3, 2, 0x6⟩,
  ⟨2, 5, 1, 2, 2, 1, 0x1⟩,
  ⟨1, 2, 8, 15, 288, 256, 0xffeff7dffdffdfeff7dfeff7dfedffdfeff7dfeff7dffdffdf7ff7dfeff7dffdffdf7ff7⟩,
  ⟨8, 15, 3, 5, 288, 238, 0xddeff7dded7fdfeff7fdef7fdffdf6d7efd6ddef77dfed7fdfeff7fdef7fdffdf6d7efd6⟩,
  ⟨3, 5, 4, 5, 3, 2, 0x6⟩,
  ⟨4, 5, 5, 6, 1080, 764, 0xbab9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bbbba3bbbbbbbb9bbbbababbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb1bbbbabbbbbbbbb9abbbabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbb3bbbbb9bbbbabbbbabbbb9bbbbabbbbbbbbb9bbbbabbbbbbbbb9bb3babbbbbbbbb9bbbaabbbbbbbbb9bbbbabbbbbbbbb9bbbbabbbbbb3bb9bbbbabbbbbb⟩,
  ⟨5, 6, 9, 10, 216, 160, 0xbabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb3bbbbbbbbbbbbbb⟩,
  ⟨9, 10, 14, 15, 36, 25, 0xb9bbbbb3b⟩,
  ⟨14, 15, 1, 1, 252, 169, 0xb9bbb3b3bb9abbbb3bb9bbbbb33b9bbbab3bb9bbbbb3bb93bbbb3ab9bbbbb3b⟩
]

def discBounds : List (Nat × Nat) := [
  (26, 99),
  (15, 0),
  (10, 30),
  (0, 0),
  (240, 144),
  (214, 508),
  (6, 12),
  (0, 2),
  (1, 0),
  (480, 256),
  (666, 780),
  (0, 2),
  (1424, 1956),
  (200, 248),
  (34, 23),
  (322, 311)
]

def splitIdx : Nat := 9
def jMax : Nat := 7
def delBound : Nat := 76
def rhoNum : Nat := 166379
def rhoDen : Nat := 302400
def teleCeil : Nat := 34
def constC : Nat := 110
def tailThreshold : Nat := 563797

theorem rows_len_ok : rows.length = 16 := by decide
theorem discBounds_len_ok : discBounds.length = 16 := by decide
theorem valid_ok : checkRowsValid rows splitIdx jMax = true := by decide
theorem pure_ok : checkPureRows rows splitIdx jMax = true := by decide
theorem disc_all_ok : (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by decide
theorem type1_card_ok : (type1List rows splitIdx jMax).length = 64 := by decide
theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide
theorem type2_card_ok : (type2List rows splitIdx jMax).length = 12 := by decide

end Erdos867C15dV4
