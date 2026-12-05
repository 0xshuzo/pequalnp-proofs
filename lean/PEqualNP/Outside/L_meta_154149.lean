import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154149 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046755948972507264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
