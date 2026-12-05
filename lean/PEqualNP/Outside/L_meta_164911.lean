import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164911 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608406385055970303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [4, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
