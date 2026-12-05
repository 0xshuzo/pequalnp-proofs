import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171049

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_171049

theorem PEqualNP.Outside.L_meta_171049 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914694099776307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
