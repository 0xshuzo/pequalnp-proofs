import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168685

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168685

theorem PEqualNP.Outside.L_meta_168685 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766741253834801390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
