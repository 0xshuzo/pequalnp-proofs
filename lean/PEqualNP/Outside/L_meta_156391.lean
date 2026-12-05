import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156391 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437168280912132829 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
