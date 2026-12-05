import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143327

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143327

theorem PEqualNP.Outside.L_meta_143327 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527593555721890474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
