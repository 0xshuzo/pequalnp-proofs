import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152851 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4900140694951165952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 1]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
