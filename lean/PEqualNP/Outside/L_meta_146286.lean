import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146286

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_146286

theorem PEqualNP.Outside.L_meta_146286 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335602966314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [3, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
