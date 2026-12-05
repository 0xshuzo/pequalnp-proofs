import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146693 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463290222510080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [3]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 4]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
