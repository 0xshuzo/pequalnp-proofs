import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149278 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481374072572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 9]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
