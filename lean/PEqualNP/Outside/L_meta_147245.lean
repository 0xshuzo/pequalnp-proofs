import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147245 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770589398856703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.not, [2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [10]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
