import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168464

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168464

theorem PEqualNP.Outside.L_meta_168464 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12367073283321932704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
