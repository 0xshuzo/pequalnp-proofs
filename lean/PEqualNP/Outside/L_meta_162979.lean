import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_162979 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119329591055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [5, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
