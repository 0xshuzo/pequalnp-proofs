import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153231

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_153231

theorem PEqualNP.Outside.L_meta_153231 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479160076140544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
