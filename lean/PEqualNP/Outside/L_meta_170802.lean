import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170802 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70424793516617968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
