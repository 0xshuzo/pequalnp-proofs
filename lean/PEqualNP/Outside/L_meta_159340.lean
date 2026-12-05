import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159340

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_159340

theorem PEqualNP.Outside.L_meta_159340 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507122965696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [11, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
