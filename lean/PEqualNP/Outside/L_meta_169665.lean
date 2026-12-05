import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169665 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070239891761 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.not, [2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
