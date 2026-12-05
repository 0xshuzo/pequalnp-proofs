import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153290 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925377315373055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
