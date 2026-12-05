import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167635 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422801799987589280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
