import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145352 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777201409687804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
