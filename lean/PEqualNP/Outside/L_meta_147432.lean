import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147432 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630683996433066 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
