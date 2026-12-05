import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165354 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072280786013260812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
