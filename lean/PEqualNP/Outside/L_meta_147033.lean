import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147033

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147033

theorem PEqualNP.Outside.L_meta_147033 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438580934310821802 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
