import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153286 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864197854583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 3]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
