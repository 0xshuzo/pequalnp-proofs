import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131752989261823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
