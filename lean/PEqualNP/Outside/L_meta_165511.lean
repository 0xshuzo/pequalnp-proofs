import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165511 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691151253568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
