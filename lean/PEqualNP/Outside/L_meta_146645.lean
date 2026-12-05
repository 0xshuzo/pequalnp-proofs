import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146645 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361377117311336448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [2, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
