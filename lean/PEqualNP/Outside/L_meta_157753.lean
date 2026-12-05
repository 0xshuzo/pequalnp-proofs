import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157753 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216958876309449952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
