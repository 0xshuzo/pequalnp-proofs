import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166467 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362863893543931 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
