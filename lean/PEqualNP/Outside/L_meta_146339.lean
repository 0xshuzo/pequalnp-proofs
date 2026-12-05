import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146339 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437173194345807701 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
