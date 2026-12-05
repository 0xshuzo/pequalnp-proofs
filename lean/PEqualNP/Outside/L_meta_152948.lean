import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152948 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374311181134331903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
