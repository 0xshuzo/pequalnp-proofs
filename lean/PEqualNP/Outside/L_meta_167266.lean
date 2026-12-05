import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167266 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221746210352660479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 6]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
