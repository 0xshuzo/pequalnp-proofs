import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142629

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142629

theorem PEqualNP.Outside.L_meta_142629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (886096747448503372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
