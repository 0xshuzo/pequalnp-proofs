import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147484

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147484

theorem PEqualNP.Outside.L_meta_147484 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5030316065327891919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
