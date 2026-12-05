import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154052 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641485433368817 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
