import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169729 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082040469032816640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
