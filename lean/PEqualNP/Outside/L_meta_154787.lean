import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154787 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361654739702447356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
