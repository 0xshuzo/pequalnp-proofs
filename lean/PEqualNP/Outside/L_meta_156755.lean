import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156755 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446736347063382264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [11, 12]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
