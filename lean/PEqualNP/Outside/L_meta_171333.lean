import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171333 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201949155668787 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
