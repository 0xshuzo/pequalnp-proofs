import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147837 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906243086336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 6]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
