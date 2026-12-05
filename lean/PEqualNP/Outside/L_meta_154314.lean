import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154314 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229498378649862144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
