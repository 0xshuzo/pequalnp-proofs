import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149029

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149029

theorem PEqualNP.Outside.L_meta_149029 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012746966204940288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
