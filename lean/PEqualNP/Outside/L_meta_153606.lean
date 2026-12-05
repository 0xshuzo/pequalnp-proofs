import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153606 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073340452864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
