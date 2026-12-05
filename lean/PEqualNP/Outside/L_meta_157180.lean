import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157180 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4634204017643225088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 7]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
