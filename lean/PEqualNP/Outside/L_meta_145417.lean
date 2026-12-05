import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145417

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_145417

theorem PEqualNP.Outside.L_meta_145417 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791854480444620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
