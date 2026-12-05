import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153203 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573118549950463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [1, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
