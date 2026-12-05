import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169100 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020522742939407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
