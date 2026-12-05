import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158147 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778714192008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
