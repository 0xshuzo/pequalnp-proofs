import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168719 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519497215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
