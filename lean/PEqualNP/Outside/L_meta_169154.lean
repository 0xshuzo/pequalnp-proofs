import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169154 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820940690358289 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
