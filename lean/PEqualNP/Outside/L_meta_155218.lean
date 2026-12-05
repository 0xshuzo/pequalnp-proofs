import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155218 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919150517987661141 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [0]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
