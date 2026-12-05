import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154426 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302909265360256768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 3]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
