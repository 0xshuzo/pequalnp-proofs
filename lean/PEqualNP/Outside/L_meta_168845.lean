import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168845 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365616280098246655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [4, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
