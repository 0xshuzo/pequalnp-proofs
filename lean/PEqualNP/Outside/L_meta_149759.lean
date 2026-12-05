import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149759 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387754626972672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
