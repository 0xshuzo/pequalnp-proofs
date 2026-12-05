import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155384

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_155384

theorem PEqualNP.Outside.L_meta_155384 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922126098311938047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
