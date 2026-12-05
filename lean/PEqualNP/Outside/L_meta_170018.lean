import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170018 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567690299528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
