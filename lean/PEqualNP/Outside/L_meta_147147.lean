import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147147 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521541036015360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
