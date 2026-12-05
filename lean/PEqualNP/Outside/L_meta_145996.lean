import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145996

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_145996

theorem PEqualNP.Outside.L_meta_145996 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766166006825215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
