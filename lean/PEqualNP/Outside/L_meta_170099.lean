import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170099 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708568368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [12, 9]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
