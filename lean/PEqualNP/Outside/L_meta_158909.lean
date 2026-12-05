import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158909

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_158909

theorem PEqualNP.Outside.L_meta_158909 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635840842956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
