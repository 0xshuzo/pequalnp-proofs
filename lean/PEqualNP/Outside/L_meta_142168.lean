import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142168

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142168

theorem PEqualNP.Outside.L_meta_142168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521880339415040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 6]⟩], 7⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
