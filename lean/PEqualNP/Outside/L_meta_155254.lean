import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155254

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_155254

theorem PEqualNP.Outside.L_meta_155254 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1407397705830480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
