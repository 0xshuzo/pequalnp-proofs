import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145637

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_145637

theorem PEqualNP.Outside.L_meta_145637 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433997107302498303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
