import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156214 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281487861809155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
