import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161776 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738571856445440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
