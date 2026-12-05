import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166444

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_166444

theorem PEqualNP.Outside.L_meta_166444 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4991471921532323140 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [10, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
