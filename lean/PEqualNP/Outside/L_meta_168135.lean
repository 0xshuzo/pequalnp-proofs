import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168135

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168135

theorem PEqualNP.Outside.L_meta_168135 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13546752908061507839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
