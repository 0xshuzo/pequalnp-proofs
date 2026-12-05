import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153863

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_153863

theorem PEqualNP.Outside.L_meta_153863 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489312230176434688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
