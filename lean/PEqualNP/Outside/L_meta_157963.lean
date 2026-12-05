import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157963 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72357833726754816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
