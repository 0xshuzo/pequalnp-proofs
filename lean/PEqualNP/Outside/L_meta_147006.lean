import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147006 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (273709675903216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [10, 13]⟩], 14⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
