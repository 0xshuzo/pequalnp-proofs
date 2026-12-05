import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991163383019519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
