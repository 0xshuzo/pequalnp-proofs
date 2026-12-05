import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169906 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600443116203951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
