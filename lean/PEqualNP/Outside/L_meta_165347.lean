import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165347 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11718966712658995882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
