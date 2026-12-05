import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169724 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954904807383040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
