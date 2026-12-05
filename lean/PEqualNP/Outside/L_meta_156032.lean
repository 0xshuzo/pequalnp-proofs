import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156032 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221671515150330623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
