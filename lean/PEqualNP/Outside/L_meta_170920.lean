import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170920 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158738001889381376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [4, 2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
