import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155721 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361695345157407748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
