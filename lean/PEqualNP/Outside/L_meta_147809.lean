import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147809

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147809

theorem PEqualNP.Outside.L_meta_147809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
