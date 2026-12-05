import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166982 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089590000172859477 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [4, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
