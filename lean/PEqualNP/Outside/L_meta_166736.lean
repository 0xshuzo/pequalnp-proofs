import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166736

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_166736

theorem PEqualNP.Outside.L_meta_166736 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158484986644094847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
