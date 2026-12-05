import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153159

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_153159

theorem PEqualNP.Outside.L_meta_153159 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13510798882111488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
