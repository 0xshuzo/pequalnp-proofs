import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143909

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143909

theorem PEqualNP.Outside.L_meta_143909 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814792716779520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
