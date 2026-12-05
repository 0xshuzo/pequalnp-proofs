import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144964 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263506517403816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 0]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
