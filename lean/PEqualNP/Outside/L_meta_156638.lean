import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156638 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700865453609040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
