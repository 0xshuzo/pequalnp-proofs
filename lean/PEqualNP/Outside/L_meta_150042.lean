import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150042 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16127354872383102735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [3, 0]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 9]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
