import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169143 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148913587424329728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
