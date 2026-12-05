import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156622 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6853175829143183199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.or, [0, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
