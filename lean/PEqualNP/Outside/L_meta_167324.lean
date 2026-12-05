import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167324 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791854480392192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 7]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
