import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156399 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10126498278087330816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [5, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [7, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
