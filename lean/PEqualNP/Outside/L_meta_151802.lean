import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151802

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_151802

theorem PEqualNP.Outside.L_meta_151802 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365880162888970495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
