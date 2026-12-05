import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148297 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18227471721021373684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 2]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
