import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168526

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168526

theorem PEqualNP.Outside.L_meta_168526 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374742559059607551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
