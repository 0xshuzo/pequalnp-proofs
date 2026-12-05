import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165002

theorem heck_yeah : True := trivial

end PEqualNP.Outside.L_meta_165002

theorem PEqualNP.Outside.L_meta_165002 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020522556555263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨⟨[⟨.not, [2]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
