import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168690

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_168690

theorem PEqualNP.Outside.L_meta_168690 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293032078906062677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
