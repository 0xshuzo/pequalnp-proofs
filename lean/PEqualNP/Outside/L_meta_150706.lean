import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150706 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757382009865896128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [2, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 1]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
