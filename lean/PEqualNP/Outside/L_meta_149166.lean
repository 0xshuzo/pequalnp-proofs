import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149166 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838394859535903402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
