import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166670

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_166670

theorem PEqualNP.Outside.L_meta_166670 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655081987116815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
