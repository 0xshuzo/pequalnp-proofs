import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165783 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443366322448568067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
