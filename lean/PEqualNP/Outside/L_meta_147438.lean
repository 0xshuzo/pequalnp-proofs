import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147438

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147438

theorem PEqualNP.Outside.L_meta_147438 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17587907792895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
