import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165933 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423099080443690752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
