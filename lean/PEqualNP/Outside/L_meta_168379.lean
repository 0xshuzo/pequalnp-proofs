import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168379 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419987045930762240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
