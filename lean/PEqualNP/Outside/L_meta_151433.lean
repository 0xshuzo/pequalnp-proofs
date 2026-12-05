import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151433 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674937296806687743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
