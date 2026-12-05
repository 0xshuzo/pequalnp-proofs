import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156718

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_156718

theorem PEqualNP.Outside.L_meta_156718 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000695107567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
