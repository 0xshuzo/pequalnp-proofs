import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151067

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_151067

theorem PEqualNP.Outside.L_meta_151067 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082076212825228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
