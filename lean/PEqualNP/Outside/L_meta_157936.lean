import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157936 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414959104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 3]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
