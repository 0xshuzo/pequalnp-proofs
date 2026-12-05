import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148515

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_148515

theorem PEqualNP.Outside.L_meta_148515 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573189839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [1, 12]⟩], 13⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
