import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153340 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403494997775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 2]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
