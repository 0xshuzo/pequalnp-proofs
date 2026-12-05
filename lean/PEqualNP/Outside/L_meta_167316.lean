import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167316 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384538103842012962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [3]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
