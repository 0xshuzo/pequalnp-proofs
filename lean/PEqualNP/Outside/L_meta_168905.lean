import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073452321450 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
