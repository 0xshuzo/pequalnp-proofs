import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149155

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149155

theorem PEqualNP.Outside.L_meta_149155 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446612686364999679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
