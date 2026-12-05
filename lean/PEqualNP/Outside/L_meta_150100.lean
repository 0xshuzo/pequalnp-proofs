import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150100

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_150100

theorem PEqualNP.Outside.L_meta_150100 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764700982864794880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
