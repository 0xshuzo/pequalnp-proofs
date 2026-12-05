import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150091 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56294991999744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [4, 5]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
