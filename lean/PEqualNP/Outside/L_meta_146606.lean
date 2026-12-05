import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146606

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_146606

theorem PEqualNP.Outside.L_meta_146606 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (805370880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
