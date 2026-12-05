import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154291 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365032426538856700 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
