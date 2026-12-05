import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170394

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170394

theorem PEqualNP.Outside.L_meta_170394 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152903912689233920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
