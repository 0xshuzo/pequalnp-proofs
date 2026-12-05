import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160644 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929756425779281715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
