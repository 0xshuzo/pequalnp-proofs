import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170438 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872228458687041375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
