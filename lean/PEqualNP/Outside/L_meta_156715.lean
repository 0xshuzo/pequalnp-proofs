import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156715

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_156715

theorem PEqualNP.Outside.L_meta_156715 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (288235895251797253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
