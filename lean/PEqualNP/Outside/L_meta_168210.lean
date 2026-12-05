import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168210 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (864704322796784652 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
