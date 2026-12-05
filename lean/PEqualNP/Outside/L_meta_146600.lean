import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146600 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082233978616610815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
