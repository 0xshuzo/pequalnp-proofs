import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166252 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563667123385139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
