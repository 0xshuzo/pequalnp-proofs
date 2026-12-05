import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154605 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770586177612458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
