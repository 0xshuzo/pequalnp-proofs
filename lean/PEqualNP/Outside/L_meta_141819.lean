import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141819 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451334060657868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
