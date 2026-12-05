import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153921 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084767257870663680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
