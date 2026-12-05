import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158535 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081145385545629695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
