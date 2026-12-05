import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150523 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777218522512639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
