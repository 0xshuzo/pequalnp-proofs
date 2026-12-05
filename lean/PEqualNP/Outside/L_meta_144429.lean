import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144429

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_144429

theorem PEqualNP.Outside.L_meta_144429 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489331139763223347 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
