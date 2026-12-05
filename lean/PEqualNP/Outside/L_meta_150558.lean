import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150558

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150558

theorem PEqualNP.Outside.L_meta_150558 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3044198323905833535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
