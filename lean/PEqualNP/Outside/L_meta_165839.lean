import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165839 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (86469112006652723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
