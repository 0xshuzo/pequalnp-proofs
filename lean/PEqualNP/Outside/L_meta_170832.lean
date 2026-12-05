import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170832 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297866911897223168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
