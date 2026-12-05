import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156673 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294914096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 8]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
