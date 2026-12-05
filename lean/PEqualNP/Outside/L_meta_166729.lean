import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166729 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829790621916524784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [11, 9]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
