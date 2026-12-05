import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156564 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433233270532472832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 5]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
