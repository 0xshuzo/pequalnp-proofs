import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147345 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18081665456916048622 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
