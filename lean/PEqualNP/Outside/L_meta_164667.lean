import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164667 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600444109286112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 6]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
