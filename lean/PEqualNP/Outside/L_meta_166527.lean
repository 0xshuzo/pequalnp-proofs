import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166527 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635892289501 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
