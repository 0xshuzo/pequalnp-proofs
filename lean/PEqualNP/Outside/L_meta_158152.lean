import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158152 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (74766790688768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 8]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
