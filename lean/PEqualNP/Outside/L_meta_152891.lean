import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152891

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_152891

theorem PEqualNP.Outside.L_meta_152891 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709551599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
