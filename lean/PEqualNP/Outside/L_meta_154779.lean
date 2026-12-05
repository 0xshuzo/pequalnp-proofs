import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154779 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16771660927564048576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
