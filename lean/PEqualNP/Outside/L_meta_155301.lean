import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884634316800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [7, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
