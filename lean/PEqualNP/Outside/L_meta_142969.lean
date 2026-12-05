import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142969

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142969

theorem PEqualNP.Outside.L_meta_142969 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (940422246928682767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
