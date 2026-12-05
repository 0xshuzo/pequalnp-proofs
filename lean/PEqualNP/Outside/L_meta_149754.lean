import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149754 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954174830717440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
