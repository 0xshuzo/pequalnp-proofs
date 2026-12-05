import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914690945764352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
