import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143202

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_143202

theorem PEqualNP.Outside.L_meta_143202 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45036686163353760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
