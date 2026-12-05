import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168460 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468939706203373568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
