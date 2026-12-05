import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155637 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15024008360406024192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
