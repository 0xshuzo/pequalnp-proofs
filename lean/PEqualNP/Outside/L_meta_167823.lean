import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167823 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246762042601521216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [0, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [11, 10]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
