import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155072 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395675488649120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
