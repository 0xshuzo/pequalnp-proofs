import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158149 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069682958095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
