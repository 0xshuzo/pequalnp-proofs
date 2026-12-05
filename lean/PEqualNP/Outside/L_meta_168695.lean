import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168695

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168695

theorem PEqualNP.Outside.L_meta_168695 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443918281581527040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [5, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
