import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150743 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446638524888230570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
