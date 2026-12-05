import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169095 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086456054183936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
