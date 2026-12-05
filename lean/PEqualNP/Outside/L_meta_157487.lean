import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157487 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216979823151284224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
