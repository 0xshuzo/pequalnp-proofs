import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142363

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142363

theorem PEqualNP.Outside.L_meta_142363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063013092172759040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
