import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165273

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_165273

theorem PEqualNP.Outside.L_meta_165273 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1427181841 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
