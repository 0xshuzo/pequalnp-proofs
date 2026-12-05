import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149124 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084821053169864448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
