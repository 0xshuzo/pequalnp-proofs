import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157607

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_157607

theorem PEqualNP.Outside.L_meta_157607 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (153429116750731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
