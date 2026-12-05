import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164852 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582039751047773183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
