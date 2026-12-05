import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150503 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530243715904307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
