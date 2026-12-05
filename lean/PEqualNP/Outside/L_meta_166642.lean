import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166642

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_166642

theorem PEqualNP.Outside.L_meta_166642 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3378580188823551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
