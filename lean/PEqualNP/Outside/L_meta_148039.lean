import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148039

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_148039

theorem PEqualNP.Outside.L_meta_148039 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14830298390349204943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
