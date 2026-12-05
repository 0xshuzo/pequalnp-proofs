import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144456

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_144456

theorem PEqualNP.Outside.L_meta_144456 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382470806152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
