import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150020 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708568572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 2]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
