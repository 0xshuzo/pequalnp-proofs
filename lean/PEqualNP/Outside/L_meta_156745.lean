import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156745 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090740330688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
