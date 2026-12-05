import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166563 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211109466390528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
