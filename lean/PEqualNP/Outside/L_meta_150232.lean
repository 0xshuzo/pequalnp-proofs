import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150232

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150232

theorem PEqualNP.Outside.L_meta_150232 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899916398001651712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
