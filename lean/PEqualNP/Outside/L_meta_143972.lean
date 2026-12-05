import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143972 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394107449905774591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
