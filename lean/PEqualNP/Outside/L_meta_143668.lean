import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143668 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487531952128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
