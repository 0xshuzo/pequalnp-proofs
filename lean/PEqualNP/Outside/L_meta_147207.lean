import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147207 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480568017455240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
