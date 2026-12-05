import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154513

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_154513

theorem PEqualNP.Outside.L_meta_154513 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9843048653598066841 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
