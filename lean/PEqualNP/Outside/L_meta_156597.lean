import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156597 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085324705970780927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
