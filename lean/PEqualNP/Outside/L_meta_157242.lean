import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157242 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18436892299197480908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
