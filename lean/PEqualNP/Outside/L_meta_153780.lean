import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153780 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280789786099692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
