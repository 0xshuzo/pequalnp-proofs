import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167281 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229820468816904191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
