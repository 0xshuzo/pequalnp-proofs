import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (73466090780308479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.and, [3, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩], output := 13 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
