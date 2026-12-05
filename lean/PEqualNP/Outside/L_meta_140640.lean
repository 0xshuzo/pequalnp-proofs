import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140640 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073705422592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 3]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
