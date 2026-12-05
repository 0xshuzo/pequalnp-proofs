import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159186 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320770866878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
