import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164589

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_164589

theorem PEqualNP.Outside.L_meta_164589 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (373804472875353392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
