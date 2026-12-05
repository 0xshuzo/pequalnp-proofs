import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167800

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_167800

theorem PEqualNP.Outside.L_meta_167800 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072099004415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.not, [5]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
