import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171144 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835270256731357439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 10]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
