import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154953 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748488740831402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
