import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147581

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147581

theorem PEqualNP.Outside.L_meta_147581 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438018216281309088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
