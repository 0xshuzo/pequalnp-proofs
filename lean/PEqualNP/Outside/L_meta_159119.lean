import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159119 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228416231299312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
