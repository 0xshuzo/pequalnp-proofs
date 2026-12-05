import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153263 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (54975581401600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
