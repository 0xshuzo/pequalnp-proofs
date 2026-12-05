import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157802

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_157802

theorem PEqualNP.Outside.L_meta_157802 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6917529023346114560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
