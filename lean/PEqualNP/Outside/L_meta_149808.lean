import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149808 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14180925710571195596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [0, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 1]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
