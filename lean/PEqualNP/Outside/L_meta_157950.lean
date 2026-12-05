import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157950 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71870672866858495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
