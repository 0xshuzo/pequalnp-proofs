import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151907

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_151907

theorem PEqualNP.Outside.L_meta_151907 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481222617079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
