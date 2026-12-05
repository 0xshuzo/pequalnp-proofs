import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169066 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250822331206969856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
