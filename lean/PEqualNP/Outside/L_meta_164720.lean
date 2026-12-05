import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164720

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_164720

theorem PEqualNP.Outside.L_meta_164720 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71495735878562815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
