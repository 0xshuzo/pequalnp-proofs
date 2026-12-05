import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155567 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961134401138607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
