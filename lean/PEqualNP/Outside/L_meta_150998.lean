import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150998 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889369480108179455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [4, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [8, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
