import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164458 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105675800653594624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
