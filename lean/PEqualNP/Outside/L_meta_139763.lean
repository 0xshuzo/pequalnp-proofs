import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139763 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982325021313024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
