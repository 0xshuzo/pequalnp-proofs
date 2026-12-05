import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147433 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459715410076019234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
