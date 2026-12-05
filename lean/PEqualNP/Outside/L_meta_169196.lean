import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169196 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226344772321201152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
