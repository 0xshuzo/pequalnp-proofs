import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147159 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782621921543716864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 4]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
