import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481307160575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
