import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156252 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578721384708931455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
