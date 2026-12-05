import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153140206950416384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
