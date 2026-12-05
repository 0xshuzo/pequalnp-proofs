import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158367

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_158367

theorem PEqualNP.Outside.L_meta_158367 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446516410378088688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
