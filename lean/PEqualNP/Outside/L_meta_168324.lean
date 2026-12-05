import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168324 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592570494725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [2]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
