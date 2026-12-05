import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168663 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230567992202087631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
