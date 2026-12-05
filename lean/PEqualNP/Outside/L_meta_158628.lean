import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158628

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_158628

theorem PEqualNP.Outside.L_meta_158628 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709535039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
