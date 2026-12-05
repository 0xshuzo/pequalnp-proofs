import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143293 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2305596714850918399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
