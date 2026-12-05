import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168427 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459715994191569056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 8]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
