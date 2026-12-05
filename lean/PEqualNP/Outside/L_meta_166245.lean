import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166245 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073118997708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [10, 1]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
