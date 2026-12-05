import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152885

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_152885

theorem PEqualNP.Outside.L_meta_152885 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072245466694975616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
