import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156062 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462809186172928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 4]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
