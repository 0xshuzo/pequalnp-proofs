import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142393

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142393

theorem PEqualNP.Outside.L_meta_142393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152921500311879680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
