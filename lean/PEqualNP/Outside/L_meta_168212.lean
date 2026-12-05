import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168212 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388776879521772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [1, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
