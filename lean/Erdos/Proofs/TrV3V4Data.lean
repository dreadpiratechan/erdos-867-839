import Erdos.Proofs.IntervalCert

/-! # Generated Tight Interval-Row Certificate Data (tr_166729_302400.json)
    delta = 166729/302400 = 0.551352513228
    rows = 18 (split = 11, Jmax = 7, max_p = 1728, max_jp = 6048)
    D_del = 108 (T1 = 90, T2 = 18)
    Upgrade A (tele): disc = 50.5921, tele_floor = 0.9479, total = 51.5400 <= 52
    C_tele = 160 (vs naive 169), N_tail = 118299 -/

namespace Erdos867TrV3V4
open Erdos867Interval

def rows : List Row := [
  ⟨1, 8, 2, 15, 24, 7, 0x209249⟩,
  ⟨2, 15, 4, 25, 12, 3, 0x241⟩,
  ⟨4, 25, 1, 6, 24, 6, 0x816110⟩,
  ⟨1, 6, 8, 45, 36, 10, 0x110c30186⟩,
  ⟨8, 45, 1, 5, 24, 5, 0x49048⟩,
  ⟨1, 5, 1, 4, 1, 1, 0x1⟩,
  ⟨1, 4, 4, 15, 864, 303, 0xc081f18e20631f02078810231881f18e204081e2078e388103c7038e38e207c6300638e381c7030238e3818f020408e31f02310230238181f18c08e31f03038818811881f18e204081e3038e388103c7038e38c018c6300638e381c7810238e3c0c7020408e31f0231881023⟩,
  ⟨4, 15, 3, 10, 144, 46, 0xca04a40a04a4086e0eca40a40a04a4086e0e⟩,
  ⟨3, 10, 1, 3, 12, 6, 0xd16⟩,
  ⟨1, 3, 2, 5, 3, 2, 0x6⟩,
  ⟨2, 5, 1, 2, 2, 1, 0x1⟩,
  ⟨1, 2, 8, 15, 1728, 1333, 0x5f5ffe7f55eb73d79ff3f79daf55fcfff5f57bbf3ff9ff3ded7bfe7f55ef7bd7bbf3ff9ff77f56bff5f57bd7bd7bbf3ffd7d5ef5f9fd7bd7bd7bd7bbf7755ef7bddfbbf7bd7bd7bd7f3f5ef5fd7df9fbbd7bd7bd7f5f7ad5fddff3ff9fbbd7bdef55fcffbd6ff9ff3df9fbbd7f5f7e7f55eb73df9ff3d79daf55fcfdf5fd7bbf3f79ff3fed7bfe7f55ef7bd7bbf3ff9ff77f56bdf5fd7bd7bd7bbf3ffd7d5ef5f9fd7bd7bd7bdfbbf77bdef7bddfbbf7bd7bd7bd7f3f5ef57d7ff9fbbd7bd7bd5f5fdaf5fddff3ff9fbbd7bdef55fcffbd6f79ff3ff9fbbd⟩,
  ⟨8, 15, 3, 5, 288, 238, 0xddeff7dded7fdfeff7fdef7fdffdf6d7efd6ddef77dfed7fdfeff7fdef7fdffdf6d7efd6⟩,
  ⟨3, 5, 4, 5, 3, 2, 0x6⟩,
  ⟨4, 5, 5, 6, 1080, 774, 0xb8bbbbbbbbbbbbbb3bbbbbbbbabbbbb9bbbbbbb3bbbbbb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbabbbbb9b3bbbbbbbbbbbb3bbabbbbbabbbbb9bbbbbbbbbbbbbb3bbbbbbbbab3bbb9bbbbbbbbbbbabb3bbbbbbbbabbbbb9bbbbbbbbbbbbbb3bbbb3bbbabbbbb9bbbbbabbbbbbbb3bbbbbbbbabbbbb9bbbbbbbbbbbbb33bbbbbbbbabbbb⟩,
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
  (214, 508),
  (6, 12),
  (0, 2),
  (1, 0),
  (2667, 11920),
  (666, 780),
  (0, 2),
  (2052, 2034),
  (200, 248),
  (34, 23),
  (322, 311)
]

def splitIdx : Nat := 11
def jMax : Nat := 7
def delBound : Nat := 108
def rhoNum : Nat := 166729
def rhoDen : Nat := 302400
def teleCeil : Nat := 52
def constC : Nat := 160
def tailThreshold : Nat := 118299

theorem rows_len_ok : rows.length = 18 := by decide
theorem discBounds_len_ok : discBounds.length = 18 := by decide
theorem valid_ok : checkRowsValid rows splitIdx jMax = true := by decide
theorem pure_ok : checkPureRows rows splitIdx jMax = true := by decide
theorem disc_all_ok : (List.zip rows discBounds).all (fun (r, b) => checkDisc r.bits r.p r.k b.1 b.2) = true := by decide
theorem type1_card_ok : (type1List rows splitIdx jMax).length = 90 := by decide
theorem depth1_ok : checkDepth1Only rows splitIdx jMax = true := by decide
theorem type2_card_ok : (type2List rows splitIdx jMax).length = 18 := by decide

end Erdos867TrV3V4
