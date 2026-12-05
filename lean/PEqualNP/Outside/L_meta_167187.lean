import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838357331543326719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
