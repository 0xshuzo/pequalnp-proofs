import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143228

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143228

theorem PEqualNP.Outside.L_meta_143228 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180407445159935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
