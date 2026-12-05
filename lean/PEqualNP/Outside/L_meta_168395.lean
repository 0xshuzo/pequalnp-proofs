import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168395

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168395

theorem PEqualNP.Outside.L_meta_168395 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259548201515919914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
