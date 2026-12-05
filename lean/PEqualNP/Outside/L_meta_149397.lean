import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149397

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149397

theorem PEqualNP.Outside.L_meta_149397 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375248338686639872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
