import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146437 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967150617087044 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 10]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
