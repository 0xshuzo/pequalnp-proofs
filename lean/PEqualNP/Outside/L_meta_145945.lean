import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145945

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_145945

theorem PEqualNP.Outside.L_meta_145945 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18212834798890712256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
