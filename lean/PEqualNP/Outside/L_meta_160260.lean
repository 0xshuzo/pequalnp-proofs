import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160260 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374387416786989056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
