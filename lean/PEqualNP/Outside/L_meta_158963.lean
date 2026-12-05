import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158963 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779304816640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
