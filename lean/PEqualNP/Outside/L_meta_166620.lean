import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166620 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003542631772160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
