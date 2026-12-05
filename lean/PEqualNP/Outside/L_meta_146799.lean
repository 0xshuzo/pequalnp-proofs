import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146799 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263523158296716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
