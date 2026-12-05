import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149535

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_149535

theorem PEqualNP.Outside.L_meta_149535 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480599371776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
