import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689349690056245248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
