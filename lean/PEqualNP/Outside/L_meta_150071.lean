import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150071

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150071

theorem PEqualNP.Outside.L_meta_150071 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239353233499951615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
