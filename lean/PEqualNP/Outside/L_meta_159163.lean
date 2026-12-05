import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159163 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (43176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
