import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147053

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147053

theorem PEqualNP.Outside.L_meta_147053 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382472999594 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
