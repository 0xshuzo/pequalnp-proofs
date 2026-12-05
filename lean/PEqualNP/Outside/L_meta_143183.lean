import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143183

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143183

theorem PEqualNP.Outside.L_meta_143183 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492825600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩], 7⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
