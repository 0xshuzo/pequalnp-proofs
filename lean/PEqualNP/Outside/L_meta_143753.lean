import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143753 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723399520599146496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [2]⟩, ⟨.not, [8]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [13, 9]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
