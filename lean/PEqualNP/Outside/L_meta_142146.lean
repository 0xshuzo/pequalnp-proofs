import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470685151231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
