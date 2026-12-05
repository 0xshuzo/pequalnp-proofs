import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141346 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216922729864678400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
