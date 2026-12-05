import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145486

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_145486

theorem PEqualNP.Outside.L_meta_145486 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914689810432085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
