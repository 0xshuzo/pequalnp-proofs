import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150644

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150644

theorem PEqualNP.Outside.L_meta_150644 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838122216443609088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
