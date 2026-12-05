import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167398

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167398

theorem PEqualNP.Outside.L_meta_167398 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225040738225935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
