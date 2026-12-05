import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166587 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433715636822802432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 4]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
