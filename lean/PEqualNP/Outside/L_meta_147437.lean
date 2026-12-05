import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147437

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147437

theorem PEqualNP.Outside.L_meta_147437 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262710264594431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
