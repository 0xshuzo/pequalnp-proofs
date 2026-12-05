import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150963

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150963

theorem PEqualNP.Outside.L_meta_150963 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395259538066636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
