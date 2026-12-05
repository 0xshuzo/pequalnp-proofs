import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146329 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444768221249207032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
