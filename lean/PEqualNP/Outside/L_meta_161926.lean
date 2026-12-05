import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161926

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_161926

theorem PEqualNP.Outside.L_meta_161926 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196765948389578188 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
