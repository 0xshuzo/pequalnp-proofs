import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155204

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_155204

theorem PEqualNP.Outside.L_meta_155204 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17510262536634888960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
