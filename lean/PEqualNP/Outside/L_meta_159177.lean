import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159177 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (539025632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
