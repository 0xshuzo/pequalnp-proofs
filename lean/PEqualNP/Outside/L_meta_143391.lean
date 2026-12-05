import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3399952805081907199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
