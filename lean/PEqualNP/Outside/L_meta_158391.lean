import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13474957004921416192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [1]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [11, 3]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
