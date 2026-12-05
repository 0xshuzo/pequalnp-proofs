import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374962461368449792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
