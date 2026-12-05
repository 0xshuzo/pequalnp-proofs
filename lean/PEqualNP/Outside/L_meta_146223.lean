import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641502613238000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
