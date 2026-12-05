import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157706 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073574774647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
