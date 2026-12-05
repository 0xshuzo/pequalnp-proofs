import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164963 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973571336432783116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [9, 8]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
