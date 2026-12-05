import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166993 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (758856537388613632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 6]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
