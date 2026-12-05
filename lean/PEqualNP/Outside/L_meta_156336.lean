import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156336

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_156336

theorem PEqualNP.Outside.L_meta_156336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302028405683379677 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
