import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155671 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442240542800609295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [3, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
