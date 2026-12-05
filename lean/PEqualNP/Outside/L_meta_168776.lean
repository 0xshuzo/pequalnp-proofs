import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168776 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (211930866315504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
