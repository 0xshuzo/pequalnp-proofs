import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165836 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1224996691116036096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [2, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 9]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
