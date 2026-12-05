import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150575

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150575

theorem PEqualNP.Outside.L_meta_150575 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655080629251855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
