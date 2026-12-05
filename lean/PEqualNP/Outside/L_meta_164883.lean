import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164883 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14964001044427362218 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
