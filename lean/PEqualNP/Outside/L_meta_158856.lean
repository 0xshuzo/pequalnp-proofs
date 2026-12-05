import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158856 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442433580105772960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 0]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
