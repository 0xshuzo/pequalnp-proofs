import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170833

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170833

theorem PEqualNP.Outside.L_meta_170833 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10126498281321974988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [1, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
