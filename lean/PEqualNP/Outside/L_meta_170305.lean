import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170305

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170305

theorem PEqualNP.Outside.L_meta_170305 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17188250249746640554 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
