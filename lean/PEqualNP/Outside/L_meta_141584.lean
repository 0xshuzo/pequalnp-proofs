import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141584

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_141584

theorem PEqualNP.Outside.L_meta_141584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216176084926922496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
