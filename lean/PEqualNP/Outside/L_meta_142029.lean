import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142029 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082229529030489075 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
