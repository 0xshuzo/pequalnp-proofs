import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14810313358607122432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [12, 5]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
