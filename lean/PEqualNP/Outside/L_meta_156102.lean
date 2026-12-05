import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156102

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_156102

theorem PEqualNP.Outside.L_meta_156102 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197558131004669952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
