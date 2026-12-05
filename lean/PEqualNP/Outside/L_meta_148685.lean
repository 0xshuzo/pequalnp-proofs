import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148685

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_148685

theorem PEqualNP.Outside.L_meta_148685 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446647320981209088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
