import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157224 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (363671219092587788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
