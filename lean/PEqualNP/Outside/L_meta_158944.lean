import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158944 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229709484882456624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
