import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156705 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446466120605971251 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [3, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
