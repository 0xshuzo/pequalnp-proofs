import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168275 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11592407005672800448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
