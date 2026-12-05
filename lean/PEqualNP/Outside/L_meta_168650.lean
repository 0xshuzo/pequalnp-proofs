import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168650 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262705969692654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [4]⟩, ⟨.and, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
