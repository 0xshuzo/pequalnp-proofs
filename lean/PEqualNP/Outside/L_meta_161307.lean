import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161307

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_161307

theorem PEqualNP.Outside.L_meta_161307 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72620539982774271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
