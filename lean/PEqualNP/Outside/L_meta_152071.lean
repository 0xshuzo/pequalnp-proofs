import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152071 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9626370330066944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
