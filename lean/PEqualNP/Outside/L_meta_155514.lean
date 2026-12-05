import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155514 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (45036683479023615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 6]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
