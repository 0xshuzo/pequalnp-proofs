import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170523 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (936468342749724927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
