import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166774 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532138800975631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [5, 9]⟩, ⟨.not, [2]⟩, ⟨.or, [11, 10]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
