import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153338 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4026580992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
