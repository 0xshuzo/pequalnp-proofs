import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153323 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369619932954099712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 4]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
