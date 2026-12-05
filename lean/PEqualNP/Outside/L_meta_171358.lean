import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171358 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062530730494263295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
