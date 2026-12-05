import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158349

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_158349

theorem PEqualNP.Outside.L_meta_158349 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689346327955845360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
