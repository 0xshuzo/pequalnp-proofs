import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157453

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_157453

theorem PEqualNP.Outside.L_meta_157453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415777430555840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
