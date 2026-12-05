import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170771

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170771

theorem PEqualNP.Outside.L_meta_170771 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344486869093318656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
