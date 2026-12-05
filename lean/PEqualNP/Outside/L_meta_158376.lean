import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158376

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_158376

theorem PEqualNP.Outside.L_meta_158376 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923606038015212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
