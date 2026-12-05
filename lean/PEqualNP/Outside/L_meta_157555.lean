import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157555 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140865880123768831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
