import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_422_aux

set_option maxRecDepth 100000 in
theorem main :
    2 ^ 175 ≤ 55248663568270163281734266462763745823027331949980581 ∧
      239 < 1800 ∧
      40 * (40 - 1) ≤ 1800 - 239 ∧
      2 ^ 520 ≤ ((2 ^ 61 - 1) / (16 * 1800 * 40 ^ 4 * (Nat.log 2 (2 ^ 61 - 1) + 1) ^ 2)) ^ 40 := by
  first
    | decide +kernel
    | decide
    | rfl

end PEqualNP.Outside.L_clb_422_aux

theorem PEqualNP.Outside.L_clb_422 :
    2 ^ 175 ≤ 55248663568270163281734266462763745823027331949980581 ∧
      239 < 1800 ∧
      40 * (40 - 1) ≤ 1800 - 239 ∧
      2 ^ 520 ≤ ((2 ^ 61 - 1) / (16 * 1800 * 40 ^ 4 * (Nat.log 2 (2 ^ 61 - 1) + 1) ^ 2)) ^ 40 :=
  PEqualNP.Outside.L_clb_422_aux.main
