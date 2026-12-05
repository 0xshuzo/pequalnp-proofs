import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889288901165623978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
