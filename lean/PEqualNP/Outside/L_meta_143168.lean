import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143168

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143168

theorem PEqualNP.Outside.L_meta_143168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3342387 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
