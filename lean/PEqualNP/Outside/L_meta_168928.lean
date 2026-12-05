import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168928

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168928

theorem PEqualNP.Outside.L_meta_168928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11381663337050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
