import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169371 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506373487397406856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
