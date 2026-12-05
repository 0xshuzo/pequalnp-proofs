import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165107

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_165107

theorem PEqualNP.Outside.L_meta_165107 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135731867392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
