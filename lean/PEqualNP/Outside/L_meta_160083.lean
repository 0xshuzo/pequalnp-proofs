import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160083 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2228394 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
