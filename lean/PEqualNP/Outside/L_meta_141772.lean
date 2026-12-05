import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141772

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_141772

theorem PEqualNP.Outside.L_meta_141772 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757183328101338124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 7]⟩], 8⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
