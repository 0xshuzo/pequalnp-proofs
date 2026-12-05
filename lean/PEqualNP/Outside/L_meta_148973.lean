import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148973

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_148973

theorem PEqualNP.Outside.L_meta_148973 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70369843605078015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
