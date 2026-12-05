import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4340622303576247500 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
