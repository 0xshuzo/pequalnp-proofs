import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152502

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_152502

theorem PEqualNP.Outside.L_meta_152502 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923606038006784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
