import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147456 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157106323533266944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 4]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
