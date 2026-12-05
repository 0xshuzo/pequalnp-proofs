import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156894

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_156894

theorem PEqualNP.Outside.L_meta_156894 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600444105747114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
