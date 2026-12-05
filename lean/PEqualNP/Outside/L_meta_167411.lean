import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167411

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167411

theorem PEqualNP.Outside.L_meta_167411 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388627414712064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
