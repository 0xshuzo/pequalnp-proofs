import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148409 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281472972423167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [6, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
