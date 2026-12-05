import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149233

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149233

theorem PEqualNP.Outside.L_meta_149233 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816762181795971072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
