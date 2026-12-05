import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169606 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455920947215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
