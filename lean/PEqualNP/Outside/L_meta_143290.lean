import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143290 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727173013225600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
