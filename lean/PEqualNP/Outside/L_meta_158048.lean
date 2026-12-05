import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158048 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (152325310155402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
