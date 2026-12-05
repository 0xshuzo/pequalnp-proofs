import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152696 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362204435641663522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
