import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154319 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4278222848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
