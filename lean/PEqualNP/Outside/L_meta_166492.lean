import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166492 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563740137829171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
