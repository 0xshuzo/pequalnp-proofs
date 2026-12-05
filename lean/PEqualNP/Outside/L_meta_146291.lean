import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146291 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699843008729535829 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
