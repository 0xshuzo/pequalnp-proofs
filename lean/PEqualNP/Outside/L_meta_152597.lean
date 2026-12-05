import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152597

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_152597

theorem PEqualNP.Outside.L_meta_152597 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709548885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
