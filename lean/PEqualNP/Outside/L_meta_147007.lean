import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147007 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428729400316592042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
