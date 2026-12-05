import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_159202 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014673399972032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
