import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170001 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4291624896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
