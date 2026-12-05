import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167462

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167462

theorem PEqualNP.Outside.L_meta_167462 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429011098633043955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
