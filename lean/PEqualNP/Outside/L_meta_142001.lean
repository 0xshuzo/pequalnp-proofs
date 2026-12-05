import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142001 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700030658714009599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
