import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155281 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389316800420772402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
