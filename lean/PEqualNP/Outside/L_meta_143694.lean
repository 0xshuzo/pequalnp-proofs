import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143694 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75642964034764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
