import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166850 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691086748549891 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 9]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
