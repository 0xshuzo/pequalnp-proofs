import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155991

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_155991

theorem PEqualNP.Outside.L_meta_155991 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67553994427269375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
