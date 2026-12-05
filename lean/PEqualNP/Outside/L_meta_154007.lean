import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154007 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914871625143679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
