import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151796 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072196900518537898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
