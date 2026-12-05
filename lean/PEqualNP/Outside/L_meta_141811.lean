import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141811 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427603482090126267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [13, 0]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
