import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157856

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_157856

theorem PEqualNP.Outside.L_meta_157856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297642285107642496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
