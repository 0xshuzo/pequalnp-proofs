import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170155

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170155

theorem PEqualNP.Outside.L_meta_170155 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914689804861525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
