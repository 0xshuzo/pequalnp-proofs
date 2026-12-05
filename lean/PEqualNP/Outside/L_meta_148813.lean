import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148813 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428954804496679104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
