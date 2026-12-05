import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155512 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4456448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
