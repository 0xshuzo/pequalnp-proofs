import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143421 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889329742009651151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
