import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170152 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748492454232063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
