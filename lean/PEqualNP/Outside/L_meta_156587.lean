import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771674839819192320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
