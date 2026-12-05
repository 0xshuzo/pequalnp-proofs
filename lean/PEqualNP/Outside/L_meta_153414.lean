import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153414 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463479201072332 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [2, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 4]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
