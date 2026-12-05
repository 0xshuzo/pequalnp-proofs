import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151619

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_151619

theorem PEqualNP.Outside.L_meta_151619 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4042281040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
