import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168565 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940522713522176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
