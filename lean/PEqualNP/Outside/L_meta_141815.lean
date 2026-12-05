import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141815 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699976786066853632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
