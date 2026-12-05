import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159436

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_159436

theorem PEqualNP.Outside.L_meta_159436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3158064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
