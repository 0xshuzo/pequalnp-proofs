import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157550 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3722844117934945024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
