import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143432

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143432

theorem PEqualNP.Outside.L_meta_143432 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738029784001413120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
