import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146425 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743523953737599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
