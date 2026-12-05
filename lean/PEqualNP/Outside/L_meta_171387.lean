import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171387 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216910359213506560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [6, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
