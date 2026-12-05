import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157368 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14703351510247407616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
