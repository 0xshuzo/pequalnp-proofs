import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169003 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892507318845248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
