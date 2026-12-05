import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142828

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142828

theorem PEqualNP.Outside.L_meta_142828 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373277983784500986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
