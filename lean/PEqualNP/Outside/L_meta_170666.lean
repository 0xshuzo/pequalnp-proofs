import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170666 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3710741242825408511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
