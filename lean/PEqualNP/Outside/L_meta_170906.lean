import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170906 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361601740058709196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
