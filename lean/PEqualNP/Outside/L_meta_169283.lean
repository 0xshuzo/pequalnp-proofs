import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169283 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13297080796893980808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.or, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [10, 12]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
