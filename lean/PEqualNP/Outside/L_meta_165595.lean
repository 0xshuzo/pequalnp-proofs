import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3690487960328159039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
