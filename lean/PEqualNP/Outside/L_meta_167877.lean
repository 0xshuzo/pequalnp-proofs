import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167877 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598736969728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
