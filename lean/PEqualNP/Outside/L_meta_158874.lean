import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158874 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383899118250 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
