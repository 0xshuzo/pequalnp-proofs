import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143456 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379101087560871695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
