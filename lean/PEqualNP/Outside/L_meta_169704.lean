import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169704

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_169704

theorem PEqualNP.Outside.L_meta_169704 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889242541276037120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
