import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161514 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432968357202300687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
