import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167764 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17868022689000620160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
