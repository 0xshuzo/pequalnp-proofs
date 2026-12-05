import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152943 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757226373122686975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
