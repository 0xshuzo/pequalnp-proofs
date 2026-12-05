import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167342 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777215423202372 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
