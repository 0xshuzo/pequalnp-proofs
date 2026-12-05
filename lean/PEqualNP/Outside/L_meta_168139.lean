import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168139 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446546488034085964 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
