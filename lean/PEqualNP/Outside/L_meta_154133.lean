import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154133

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_154133

theorem PEqualNP.Outside.L_meta_154133 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481391045370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
