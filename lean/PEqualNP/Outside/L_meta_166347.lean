import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166347 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743197536201386 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
