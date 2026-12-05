import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150095

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150095

theorem PEqualNP.Outside.L_meta_150095 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15408456814156628160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
