import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167678 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17662252961872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
