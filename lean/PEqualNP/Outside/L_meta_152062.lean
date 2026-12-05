import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152062 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069418778623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
