import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165466

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_165466

theorem PEqualNP.Outside.L_meta_165466 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336698809286655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
