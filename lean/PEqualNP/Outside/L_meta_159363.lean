import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159363 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684576895621545770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 9]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
