import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146343 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932776479555839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 9]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
