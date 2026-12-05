import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151374 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048501600175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [12, 3]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
