import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165097 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3311419790099 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
