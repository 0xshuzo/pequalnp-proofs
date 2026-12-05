import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166002 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158391015452442624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
