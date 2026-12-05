import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146182 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689313630369813299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
