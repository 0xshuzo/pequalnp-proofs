import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294098524778068730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
