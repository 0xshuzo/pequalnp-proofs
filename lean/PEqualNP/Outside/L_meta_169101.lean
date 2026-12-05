import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169101 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927518761343909888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
