import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155993 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043165727344832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
