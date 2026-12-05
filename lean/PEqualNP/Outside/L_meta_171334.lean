import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171334 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189091880960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
