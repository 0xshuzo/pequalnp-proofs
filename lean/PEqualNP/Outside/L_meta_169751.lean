import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169751 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18910741009203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
