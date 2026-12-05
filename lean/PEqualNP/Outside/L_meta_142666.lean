import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142666

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142666

theorem PEqualNP.Outside.L_meta_142666 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617229403222899450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
