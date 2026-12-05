import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164659

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_164659

theorem PEqualNP.Outside.L_meta_164659 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198437078433792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
