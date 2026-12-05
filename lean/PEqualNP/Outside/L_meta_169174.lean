import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169174 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288259052865104384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
