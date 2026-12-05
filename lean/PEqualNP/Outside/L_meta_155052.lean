import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155052 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635886718856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
