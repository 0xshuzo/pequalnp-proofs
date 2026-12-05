import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142356

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_142356

theorem PEqualNP.Outside.L_meta_142356 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073451663360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
