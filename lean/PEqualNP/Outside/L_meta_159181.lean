import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18215086633064660168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
