import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157549 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076761061713051133 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.or, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [12, 10]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
