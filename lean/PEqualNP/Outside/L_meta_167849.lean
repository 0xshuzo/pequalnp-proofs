import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167849 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640656504680448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
