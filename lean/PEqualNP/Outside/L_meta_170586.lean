import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170586

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170586

theorem PEqualNP.Outside.L_meta_170586 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (229591771828432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
