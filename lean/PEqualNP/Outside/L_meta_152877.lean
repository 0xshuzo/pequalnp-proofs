import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152877 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17330115801897812096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
