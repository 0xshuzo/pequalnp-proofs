import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147338 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4785293650755635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
