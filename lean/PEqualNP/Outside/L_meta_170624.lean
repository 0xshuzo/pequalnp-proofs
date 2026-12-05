import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170624 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374683181119896828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [10, 9]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
