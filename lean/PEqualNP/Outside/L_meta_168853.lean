import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168853 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (687194808480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
