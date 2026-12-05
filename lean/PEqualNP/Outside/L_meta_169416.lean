import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169416 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009285039088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
