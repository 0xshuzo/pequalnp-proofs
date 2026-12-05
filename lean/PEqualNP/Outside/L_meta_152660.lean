import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152660

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_152660

theorem PEqualNP.Outside.L_meta_152660 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750698403954688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
