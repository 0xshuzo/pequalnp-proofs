import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149321

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149321

theorem PEqualNP.Outside.L_meta_149321 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335600869130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
