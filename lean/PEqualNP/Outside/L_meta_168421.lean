import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168421 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394379371708416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
