import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151439 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3569117823807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 7]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
