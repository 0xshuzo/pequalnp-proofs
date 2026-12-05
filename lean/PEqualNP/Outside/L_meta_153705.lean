import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153705

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_153705

theorem PEqualNP.Outside.L_meta_153705 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214378477005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
