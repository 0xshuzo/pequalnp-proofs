import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148932 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442381765620301952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 9]⟩], output := 10 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
