import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153262 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316420164648959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [2, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
