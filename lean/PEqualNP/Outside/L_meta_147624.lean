import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147624

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_147624

theorem PEqualNP.Outside.L_meta_147624 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14987944374711607295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
