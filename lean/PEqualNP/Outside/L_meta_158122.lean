import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158122 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743030016573196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
