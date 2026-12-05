import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144643

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_144643

theorem PEqualNP.Outside.L_meta_144643 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730823735443456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
