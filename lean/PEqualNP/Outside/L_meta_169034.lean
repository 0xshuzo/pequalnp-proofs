import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169034 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248005156686976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
