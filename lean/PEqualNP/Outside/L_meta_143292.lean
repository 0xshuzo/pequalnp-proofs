import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143292 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208160586240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
