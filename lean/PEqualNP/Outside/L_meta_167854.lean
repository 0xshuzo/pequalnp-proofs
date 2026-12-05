import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167854

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167854

theorem PEqualNP.Outside.L_meta_167854 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213827298778975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
