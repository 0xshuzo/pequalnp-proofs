import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159167 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6143191093262483392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [3, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
