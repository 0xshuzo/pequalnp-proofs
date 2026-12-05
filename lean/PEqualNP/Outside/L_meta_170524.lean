import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170524

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170524

theorem PEqualNP.Outside.L_meta_170524 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630850633710 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
