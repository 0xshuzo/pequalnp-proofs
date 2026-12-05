import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169429 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640793933148240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
