import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167668

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167668

theorem PEqualNP.Outside.L_meta_167668 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598732775406 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [0, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
