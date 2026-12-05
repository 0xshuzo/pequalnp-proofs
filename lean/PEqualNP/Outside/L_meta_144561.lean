import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144561

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_144561

theorem PEqualNP.Outside.L_meta_144561 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009285020160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
