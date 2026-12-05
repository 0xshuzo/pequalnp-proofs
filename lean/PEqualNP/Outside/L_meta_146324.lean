import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146324 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085091597454869775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
