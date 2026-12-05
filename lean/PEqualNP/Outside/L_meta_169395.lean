import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169395 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897164100096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
