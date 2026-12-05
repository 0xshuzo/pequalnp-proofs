import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156007 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914669761331200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
