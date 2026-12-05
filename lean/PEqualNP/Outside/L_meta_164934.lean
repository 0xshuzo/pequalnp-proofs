import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164934

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_164934

theorem PEqualNP.Outside.L_meta_164934 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650537911779328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
