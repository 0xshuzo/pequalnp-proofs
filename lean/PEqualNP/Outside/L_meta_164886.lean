import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164886 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083695199997194400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
