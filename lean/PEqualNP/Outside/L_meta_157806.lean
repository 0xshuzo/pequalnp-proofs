import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157806 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259558680372744079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
