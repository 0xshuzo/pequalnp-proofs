import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170614

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170614

theorem PEqualNP.Outside.L_meta_170614 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838394859013799935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
