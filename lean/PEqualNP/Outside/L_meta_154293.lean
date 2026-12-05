import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154293 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3742548397085700864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
