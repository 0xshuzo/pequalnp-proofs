import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165654 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691809179519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
