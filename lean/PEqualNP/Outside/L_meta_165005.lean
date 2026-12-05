import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165005 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608405507451007795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
