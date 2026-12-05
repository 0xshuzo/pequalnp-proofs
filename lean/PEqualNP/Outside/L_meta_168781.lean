import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168781

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168781

theorem PEqualNP.Outside.L_meta_168781 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441883866096122794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
