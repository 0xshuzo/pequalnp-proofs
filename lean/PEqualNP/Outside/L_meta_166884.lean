import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166884

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_166884

theorem PEqualNP.Outside.L_meta_166884 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (274010197 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
