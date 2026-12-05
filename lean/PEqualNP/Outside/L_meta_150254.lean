import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150254 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635894386685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [3, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
