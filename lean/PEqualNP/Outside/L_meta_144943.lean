import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144943 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043207599065224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
