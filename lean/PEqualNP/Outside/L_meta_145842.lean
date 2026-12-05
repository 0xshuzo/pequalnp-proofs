import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145842 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361394228461047824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 2]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
