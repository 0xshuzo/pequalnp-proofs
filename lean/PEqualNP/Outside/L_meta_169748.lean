import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169748

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_169748

theorem PEqualNP.Outside.L_meta_169748 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102593913347855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
