import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169930 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771601164822577407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
