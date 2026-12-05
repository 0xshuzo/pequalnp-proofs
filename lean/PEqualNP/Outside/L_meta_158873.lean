import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158873 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4323521616999936000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
