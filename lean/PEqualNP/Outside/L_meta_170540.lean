import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170540 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070914266143129600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 5]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
