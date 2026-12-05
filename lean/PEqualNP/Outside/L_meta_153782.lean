import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153782 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481222619135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
