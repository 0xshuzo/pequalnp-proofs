import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166616 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18403677745132797798 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 3]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
