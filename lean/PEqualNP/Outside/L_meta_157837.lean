import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157837 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432670329165709312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [9, 4]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
