import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149820

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149820

theorem PEqualNP.Outside.L_meta_149820 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744030748737365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
