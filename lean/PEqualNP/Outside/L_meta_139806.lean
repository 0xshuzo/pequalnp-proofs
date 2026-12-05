import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139806 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259626012575059148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
