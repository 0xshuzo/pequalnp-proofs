import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166437 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446659634652459827 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 4]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
