import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146413 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9151437590249893888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [13, 12]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
