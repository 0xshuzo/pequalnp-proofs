import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147192 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899648762707967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [4]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [13, 3]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
