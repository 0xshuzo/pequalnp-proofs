import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149389

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149389

theorem PEqualNP.Outside.L_meta_149389 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408446370013245552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
