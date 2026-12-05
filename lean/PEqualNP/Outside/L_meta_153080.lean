import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153080 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217282120677322992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [2, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
