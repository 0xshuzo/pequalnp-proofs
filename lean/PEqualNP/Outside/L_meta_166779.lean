import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166779 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361377598344528064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
