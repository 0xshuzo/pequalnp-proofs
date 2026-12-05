import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143450

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143450

theorem PEqualNP.Outside.L_meta_143450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432257496909121672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
