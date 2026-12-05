import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141165 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432372086636605632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
