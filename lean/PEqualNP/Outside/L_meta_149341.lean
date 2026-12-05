import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149341 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084988019189414650 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
