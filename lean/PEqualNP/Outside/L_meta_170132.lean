import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170132

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_170132

theorem PEqualNP.Outside.L_meta_170132 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320720337800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
