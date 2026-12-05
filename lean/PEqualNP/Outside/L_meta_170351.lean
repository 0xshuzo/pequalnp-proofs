import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170351 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820867675918609 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
