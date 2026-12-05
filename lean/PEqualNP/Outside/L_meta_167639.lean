import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13816973012076838911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
