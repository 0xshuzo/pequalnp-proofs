import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168155 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723390733096058880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
