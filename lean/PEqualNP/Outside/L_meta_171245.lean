import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171245 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723907503063826431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
