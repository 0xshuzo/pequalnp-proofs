import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_145983 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069415571215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
