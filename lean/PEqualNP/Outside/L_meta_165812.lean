import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446468121808076800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
