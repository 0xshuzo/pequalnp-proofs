import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155297 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743047212367632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
