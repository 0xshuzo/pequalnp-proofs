import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167317 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757398570387431391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
