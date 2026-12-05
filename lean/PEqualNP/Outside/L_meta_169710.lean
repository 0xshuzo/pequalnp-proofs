import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169710 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13137547023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [3, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
