import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167643 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709550846 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [12, 1]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
