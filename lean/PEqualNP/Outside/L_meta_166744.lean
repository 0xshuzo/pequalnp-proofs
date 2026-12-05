import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166744 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563667105489442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
