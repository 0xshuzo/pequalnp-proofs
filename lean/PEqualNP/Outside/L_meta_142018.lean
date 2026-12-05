import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142018

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142018

theorem PEqualNP.Outside.L_meta_142018 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481513768751411 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
