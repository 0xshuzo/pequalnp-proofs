import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157931

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_157931

theorem PEqualNP.Outside.L_meta_157931 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62206334930845781 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
