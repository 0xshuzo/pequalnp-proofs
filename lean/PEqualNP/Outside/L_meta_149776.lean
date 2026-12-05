import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149776 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681743445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
