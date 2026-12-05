import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164786 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743197532880640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [1]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
