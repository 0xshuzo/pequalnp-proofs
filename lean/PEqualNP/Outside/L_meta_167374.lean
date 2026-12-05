import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167374 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574515958080913600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [1, 5]⟩, ⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
