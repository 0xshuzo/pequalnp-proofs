import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146595

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_146595

theorem PEqualNP.Outside.L_meta_146595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889242541288636608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
