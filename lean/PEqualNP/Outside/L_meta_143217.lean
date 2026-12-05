import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143217

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143217

theorem PEqualNP.Outside.L_meta_143217 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610621632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
