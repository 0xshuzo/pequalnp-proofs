import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154332 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392700049252417536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
