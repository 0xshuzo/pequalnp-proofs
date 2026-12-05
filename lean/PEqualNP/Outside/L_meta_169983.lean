import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169983 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578658701067415795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
