import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144316 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259550953726576776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
