import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157554 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086439567811932405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 6]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
