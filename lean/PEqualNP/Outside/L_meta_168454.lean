import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168454 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726480718188543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
