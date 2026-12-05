import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157445 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709355000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
