import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158299

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_158299

theorem PEqualNP.Outside.L_meta_158299 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148952219229102626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
