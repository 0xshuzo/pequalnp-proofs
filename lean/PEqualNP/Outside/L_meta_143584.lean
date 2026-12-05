import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8913032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
