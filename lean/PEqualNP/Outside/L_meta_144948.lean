import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144948

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_144948

theorem PEqualNP.Outside.L_meta_144948 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382557249455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
