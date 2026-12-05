import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167290 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708714288844636160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
