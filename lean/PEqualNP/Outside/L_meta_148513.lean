import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148513 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432371261750439936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
