import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156105 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158790778715959296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
