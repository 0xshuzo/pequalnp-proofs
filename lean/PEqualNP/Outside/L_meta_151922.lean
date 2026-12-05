import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151922

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_151922

theorem PEqualNP.Outside.L_meta_151922 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374702998099070725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
