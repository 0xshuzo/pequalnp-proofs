import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629771063994928332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
