import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170911 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459530546093621760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 0]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
