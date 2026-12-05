import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148066 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18228597638108347640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
