import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153567 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427653555388576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
