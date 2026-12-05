import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155534 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709353712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
