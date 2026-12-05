import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167469 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017508566486208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [3, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
