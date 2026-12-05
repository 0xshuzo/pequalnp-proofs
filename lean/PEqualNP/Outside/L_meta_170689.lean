import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170689 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222127513927680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
