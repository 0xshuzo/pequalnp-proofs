import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151811 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148315242375168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 6]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
